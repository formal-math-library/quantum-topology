/-
Lemmas only: signed ends of triangles make the hat triangle map a chain map.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair
import Canon.Lemmas.FloerApplications.Based.Signs.HatTriangleMap
import Canon.Lemmas.FloerApplications.Based.TRI.Assembly
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SignedEnds

/-!
# Signed ends and the triangle map of a based triple

Over a class of index one that is zero at the basepoints the broken configurations have the signs
of the marked case: disc times triangle at the first vertex, carried past the degree of the first
corner at the middle one, and minus triangle times disc at the last.  When they add up to zero
over each class, the count of the rigid triangles through a cycle of the middle pair commutes with
the signed hat differentials (Ozsváth and Szabó, Theorem 8.12, with signs).

## Main results

* `FarFloer.Based.HasSignedBreakings`: the signed ends.
* `FarFloer.Based.hatTriangleMap_comp_hatSigned`: the chain map.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable {n : ℕ} {D : MultiDiagram n} {i j l : Fin n}

section

variable
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))

/-- The sign of a broken configuration of a based triple. -/
def breakingSign {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} :
    D.TriangleBreakings Jab Jbc Jac (fun _ _ _ _ => True) 0 (D.ModuliPoints K) x y v → ℤ :=
  Signs.configurationSign (fun _ _ O => oab.diskSign Jab O.1.1 O.2.1)
    (fun _ _ O => obc.diskSign Jbc O.1.1 O.2.1) (fun _ _ O => oac.diskSign Jac O.1.1 O.2.1)
    (fun _ _ _ A => o.triangleSign K A.1.1 A.2.1) (fun x => (-1) ^ (o.degree x).val) x y v

/-- **Signed ends**: over each class of index one that is zero at the basepoints the signs of the
broken configurations of a based triple add up to zero. -/
def HasSignedBreakings : Prop :=
  ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (k : D.TriClass x y v),
    IsWFreeTriangle D.w k →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1 →
    ∑ᶠ t : {t // D.breakingClass Jab Jbc Jac (fun _ _ _ _ => True) 0 (D.ModuliPoints K) t = k},
      breakingSign o K t.1 = 0

end

/-- The entries of the signed hat differential of a pair as sums over the counted discs. -/
theorem hatSigned_pair_apply {a b : Fin n} (hab : a ≠ b) {A : AnalyticData (D.pair a b hab)}
    (os : Systems A)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (p q : ↥(univ : Set (D.Generator a b))) [Finite (D.DiscPoints J p.1 q.1)] :
    hatSigned os J (single p 1) q =
      ∑ᶠ O : D.DiscPoints J p.1 q.1, os.diskSign J O.1.1 O.2.1 := by
  classical
  have huniq := fun φ : D.DiscClass p.1 q.1 => DiagramClasses.existsUnique_hasClassMaslovIndex
    (D.isCurveFamily_curve a) (D.isCurveFamily_curve b) (D.transverse a b hab) φ
  refine (hatSigned_single_apply os J p q).trans ?_
  unfold CoherentOrientation.signedCount
  refine Signs.finsum_ite_mem_eq_finsum (P := IsHatClass (D.pair a b hab) p.1 q.1) _
    (fun O : D.DiscPoints J p.1 q.1 => (O.1.1, O.2.1)) ?_ fun φ O => ⟨?_, ?_⟩
  · intro s t he
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
    exact Signs.sigma_subtype_ext e₁ e₂
  · rintro ⟨⟨hμ, hw⟩, hO⟩
    exact ⟨⟨⟨φ, hw, (hμ 1).2 rfl⟩, O, hO⟩, rfl⟩
  · rintro ⟨t, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨⟨fun μ => ⟨fun hμ' => (huniq _).unique hμ' t.1.2.2, fun e => e ▸ t.1.2.2⟩, t.1.2.1⟩,
      t.2.2⟩

variable {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {Aab : AnalyticData (D.pair i j hij)}
  {Abc : AnalyticData (D.pair j l hjl)} {Aac : AnalyticData (D.pair i l hil)}
  {oab : Systems Aab} {obc : Systems Abc} {oac : Systems Aac}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} {o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G}
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The chain map.**  If the signs of the ends add up to zero and `θ` is a cycle of the middle
pair, the hat triangle map through `θ` commutes with the signed hat differentials. -/
theorem hatTriangleMap_comp_hatSigned
    [∀ x x', Finite (D.DiscPoints Jab (i := i) (j := j) x x')]
    [∀ y y', Finite (D.DiscPoints Jbc (i := j) (j := l) y y')]
    [∀ v v', Finite (D.DiscPoints Jac (i := i) (j := l) v v')]
    [∀ x y v, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K)
      (i := i) (j := j) (l := l) x y v)]
    (h : HasSignedBreakings o K) {θ : D.Generator j l}
    (hθ : hatSigned obc Jbc (single ⟨θ, mem_univ θ⟩ 1) = 0) :
    hatTriangleMap o K θ ∘ₗ hatSigned oab Jab = hatSigned oac Jac ∘ₗ hatTriangleMap o K θ := by
  classical
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have := Fintype.ofFinite ↥(univ : Set (D.Generator i j))
  have := Fintype.ofFinite ↥(univ : Set (D.Generator j l))
  have := Fintype.ofFinite ↥(univ : Set (D.Generator i l))
  let TP := fun (x : ↥(univ : Set (D.Generator i j))) (y : ↥(univ : Set (D.Generator j l)))
    (v : ↥(univ : Set (D.Generator i l))) =>
    D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K) x.1 y.1 v.1
  have htri : ∀ x y v, o.signedCount K x.1 y.1 v.1 (IsHatTriangle D i j l) =
      ∑ᶠ A : TP x y v, o.triangleSign K A.1.1 A.2.1 := by
    intro x y v
    refine Signs.finsum_ite_mem_eq_finsum _ (fun A : TP x y v => (A.1.1, A.2.1)) ?_
      fun ψ u => ⟨?_, ?_⟩
    · intro s t he
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
      exact Signs.sigma_subtype_ext e₁ e₂
    · rintro ⟨⟨hw, hμ⟩, hu⟩
      exact ⟨⟨⟨ψ, hw, (hμ 0).2 rfl, trivial⟩, u, hu⟩, rfl⟩
    · rintro ⟨t, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨⟨t.1.2.1, fun μ => ⟨fun hμ' => (Polygon.existsUnique_isTriangleIndex
        (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
        (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) _).unique hμ'
          t.1.2.2.1, fun e => e ▸ t.1.2.2.1⟩⟩, t.2.2⟩
  refine (Signs.chainMap_of_signed_entries (hatSigned oab Jab) (hatSigned obc Jbc)
    (hatSigned oac Jac) (fun x y v => ∑ᶠ A : TP x y v, o.triangleSign K A.1.1 A.2.1)
    (fun x => (-1) ^ (o.degree x.1).val) ?_ hθ _ fun x w => ?_).symm
  swap
  · rw [hatTriangleMap_single_apply, htri x ⟨θ, mem_univ θ⟩ w]
    simp [single_apply]
  intro x y w
  -- the configurations over all generators, among all
  let incl : ((Σ x' : ↥(univ : Set (D.Generator i j)), D.DiscPoints Jab x.1 x'.1 × TP x' y w) ⊕
      (Σ y' : ↥(univ : Set (D.Generator j l)), D.DiscPoints Jbc y.1 y'.1 × TP x y' w)) ⊕
      (Σ w' : ↥(univ : Set (D.Generator i l)), TP x y w' × D.DiscPoints Jac w'.1 w.1) →
      D.TriangleBreakings Jab Jbc Jac (fun _ _ _ _ => True) 0 (D.ModuliPoints K) x.1 y.1 w.1 :=
    Sum.map (Sum.map (fun t => ⟨t.1.1, t.2⟩) fun t => ⟨t.1.1, t.2⟩) fun t => ⟨t.1.1, t.2⟩
  refine Signs.signedEntries_of_configurations
    (DA := fun a a' : ↥(univ : Set (D.Generator i j)) => D.DiscPoints Jab a.1 a'.1)
    (DB := fun a a' : ↥(univ : Set (D.Generator j l)) => D.DiscPoints Jbc a.1 a'.1)
    (DC := fun a a' : ↥(univ : Set (D.Generator i l)) => D.DiscPoints Jac a.1 a'.1) (N := TP)
    (s := fun _ _ _ A => o.triangleSign K A.1.1 A.2.1) (fun x => (-1) ^ (o.degree x.1).val)
    (fun _ _ => hatSigned_pair_apply hij oab Jab _ _)
    (fun _ _ => hatSigned_pair_apply hjl obc Jbc _ _)
    (fun _ _ => hatSigned_pair_apply hil oac Jac _ _) (fun _ _ _ => rfl)
    (fun t => D.breakingClass Jab Jbc Jac (fun _ _ _ _ => True) 0 (D.ModuliPoints K) (incl t))
    fun k => ?_
  rcases isEmpty_or_nonempty {t // D.breakingClass Jab Jbc Jac (fun _ _ _ _ => True) 0
      (D.ModuliPoints K) (incl t) = k} with _ | ⟨⟨t₀, ht₀⟩⟩
  · exact finsum_of_isEmpty _
  obtain ⟨hkw, hk, -⟩ := ht₀ ▸ D.selected_breakingClass hij hjl hil D.isSpliceInvariant_true
    (incl t₀)
  refine Eq.trans ?_ (h x.1 y.1 w.1 k hkw hk)
  refine finsum_eq_of_bijective (fun t => ⟨incl t.1, t.2⟩) ⟨fun t t' he => ?_, fun t => ?_⟩
    fun t => ?_
  · refine Subtype.ext ((Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨?_, ?_⟩, ?_⟩)
      (congrArg Subtype.val he)) <;>
    · rintro ⟨⟨a, _⟩, b⟩ ⟨⟨a', _⟩, b'⟩ e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      obtain rfl := eq_of_heq e
      rfl
  · obtain ⟨((⟨x', p⟩ | ⟨y', p⟩) | ⟨w', p⟩), ht⟩ := t
    · exact ⟨⟨.inl (.inl ⟨⟨x', mem_univ x'⟩, p⟩), ht⟩, rfl⟩
    · exact ⟨⟨.inl (.inr ⟨⟨y', mem_univ y'⟩, p⟩), ht⟩, rfl⟩
    · exact ⟨⟨.inr ⟨⟨w', mem_univ w'⟩, p⟩, ht⟩, rfl⟩
  · obtain ⟨((_ | _) | _), _⟩ := t <;> rfl

end FarFloer.Based

end
