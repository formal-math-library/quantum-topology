/-
Lemmas only: signed triangle maps with a matching by units keep the groups of graded parts.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.FilteredMaps
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquareZero
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NearMaps

/-!
# Triangle maps with a matching

On a triple of families let the signed triangle map through `θ` have units from the generators of
the first pair to part of those of the third, and let the others be matched by units of the
differential.  If the matched generators are joined by classes that avoid the basepoints and marks,
and the non-negative triangles and disks form no cycle along the matching, then the groups of all
graded parts that agree along the triangles are the same.

## Main results

* `ComparisonTheorems.HatHomology.AgreeAlongTriangles.exists_haveSameGroups`: the groups.
-/

open Set Filter Topology Manifold3 HeegaardFloer FloerAnalysis FarFloer.Based
open Finsupp (single)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {n : ℕ} {N : FarFloer.Based.MultiDiagram n}
  {Δ : MultiAnalyticData N} {i j l : Fin n} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {z : Finset N.Surface} {θ : N.Generator j l} {P : GradedPart (N.pair i j hij) z}
  {P' : GradedPart (N.pair i l hil) z}

/-- Generators joined by a rigid triangle off the basepoints and the marks have one level. -/
theorem AgreeAlongTriangles.alexander_eq (h : AgreeAlongTriangles θ P P') {x : N.Generator i j}
    {v : N.Generator i l} {ψ : TriangleClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) x.1 θ.1 v.1}
    (hψ : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0)
    {f : N.Surface → ℤ}
    (hf : HS.IsTriangleMultiplicities (N.curve i) (N.curve j) (N.curve l) ψ f)
    (h0 : ∀ p ∈ range N.w ∪ (z : Set N.Surface), f p = 0) (hx : x ∈ P.gens) :
    P'.alexander v = P.alexander x := by
  have := ((h.of_rigid hψ hf fun m => h0 _ (.inl ⟨m, rfl⟩)).2 hx).2
  rwa [Finset.sum_eq_zero fun p hp => h0 p (.inr hp), sub_zero] at this

/-- Generators joined by a class of disks off the basepoints and the marks have one level. -/
theorem GradedPart.alexander_eq {D : BasedDiagram} {z : Finset D.Surface} (P : GradedPart D z)
    {x y : D.Generator} {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1} {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (h0 : ∀ p ∈ range D.w ∪ (z : Set D.Surface), f p = 0) (hx : x ∈ P.gens) :
    P.alexander x = P.alexander y := by
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse φ
  have := (P.sub_eq hx hμ hf).2
  rwa [Finset.sum_eq_zero fun p hp => h0 p (.inr hp),
    Finset.sum_eq_zero fun m _ => h0 _ (.inl ⟨m, rfl⟩), sub_zero, sub_eq_zero] at this

/-- **Triangle maps with a matching** give the same groups of graded parts, at some pair of paths in
any two generic sets. -/
theorem AgreeAlongTriangles.exists_haveSameGroups (h : AgreeAlongTriangles θ P P')
    (hadm : N.IsAdmissible) (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (N.curve i c))
    {o : Systems (Δ.pairData i j hij)} {o' : Systems (Δ.pairData i l hil)}
    (hmap : HasGenericHatMap Δ hij hjl hil o o' θ) {E : Type*} [Finite E]
    (e : N.Generator i j ⊕ (E ⊕ E) ≃ N.Generator i l)
    (hcount : ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData i j hij).IsPath J₁ →
        (Δ.pairData j l hjl).IsPath J₂ → (Δ.pairData i l hil).IsPath J₃ →
        ∀ Pr, HoldsForGenericTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j)
            (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Pr →
          ∃ K, Pr K ∧ ∀ x, (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j)
            (range ∘ N.curve l) N.w K x.1 θ.1 (e (.inl x)).1).ncard = 1)
    (hunit : ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)) in
      𝓝[{J | (Δ.pairData i l hil).IsPath J}]
        complexStructurePath (d := N.d) (SymmetricProductSpace N.Surface N.d),
      HasOrbitSigns (Δ.pairData i l hil) J → ∀ m, IsUnit
        (hatSigned o' J (single ⟨e (.inr (.inl m)), mem_univ _⟩ 1) ⟨e (.inr (.inr m)), mem_univ _⟩))
    (htriangle : ∀ x, (∃ (ψ : TriangleClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) x.1 θ.1 (e (.inl x)).1) (f : N.Surface → ℤ),
      IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0 ∧
        HS.IsTriangleMultiplicities (N.curve i) (N.curve j) (N.curve l) ψ f ∧
        ∀ p ∈ range N.w ∪ (z : Set N.Surface), f p = 0) ∨
      ∀ f, HS.IsTriangleDomain (N.curve i) (N.curve j) (N.curve l) x.1 θ.1 (e (.inl x)).1 f →
        (∀ p ∈ range N.w, f p = 0) →
        (∀ p ∈ (univ \ (circleSet (N.curve i) ∪ circleSet (N.curve j))) \ circleSet (N.curve l),
          0 ≤ f p) → ∀ p ∈ z, f p = 0)
    (hdisk : ∀ m, (∃ (φ : WhitneyClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))
      (e (.inr (.inl m))).1 (e (.inr (.inr m))).1) (f : N.Surface → ℤ),
      IsDomain (range ∘ N.curve i) (range ∘ N.curve l) φ f ∧
        ∀ p ∈ range N.w ∪ (z : Set N.Surface), f p = 0) ∨
      ∀ (φ : WhitneyClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))
        (e (.inr (.inl m))).1 (e (.inr (.inr m))).1) f,
        IsDomain (range ∘ N.curve i) (range ∘ N.curve l) φ f → (∀ p ∈ range N.w, f p = 0) →
        (∀ p ∈ offCurves (range ∘ N.curve i) (range ∘ N.curve l), 0 ≤ f p) → ∀ p ∈ z, f p = 0)
    {T : N.Generator i j → N.Generator i l → Prop} {Q : N.Generator i l → N.Generator i l → Prop}
    (hT : ∀ x v f, HS.IsTriangleDomain (N.curve i) (N.curve j) (N.curve l) x.1 θ.1 v.1 f →
      (∀ p ∈ range N.w, f p = 0) →
      (∀ p ∈ (univ \ (circleSet (N.curve i) ∪ circleSet (N.curve j))) \ circleSet (N.curve l),
        0 ≤ f p) → T x v)
    (hQ : ∀ v v' (φ : WhitneyClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)) v.1 v'.1)
      f, IsDomain (range ∘ N.curve i) (range ∘ N.curve l) φ f → (∀ p ∈ range N.w, f p = 0) →
      (∀ p ∈ offCurves (range ∘ N.curve i) (range ∘ N.curve l), 0 ≤ f p) → Q v v')
    (acyclic : (∀ x, T x (e (.inl x))) → (∀ m, Q (e (.inr (.inl m))) (e (.inr (.inr m)))) →
      ∀ p : N.Generator i j ⊕ E, ¬ Relation.TransGen (fun p q => p ≠ q ∧
        Sum.elim T (fun m => Q (e (.inr (.inl m)))) p (e (Sum.map id Sum.inr q))) p p)
    {Good Good' : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d) → Prop}
    (hG : (Δ.pairData i j hij).HoldsForGenericPath Good)
    (hG' : (Δ.pairData i l hil).HoldsForGenericPath Good') :
    ∃ J J', Good J ∧ Good' J' ∧ P.HaveSameGroups o J P' o' J' := by
  have : Finite (N.Generator i j) := (N.pair i j hij).finite_generator
  obtain ⟨O, hO, hcount⟩ := hcount
  obtain ⟨O', hO', hunit⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hunit
  obtain ⟨J₁, hJ₁, J₂, hJ₂, J₃, hJ₃, p₁, p₂, p₃, ⟨hg, -, hsq⟩, ⟨hg', hs', hsq'⟩, Pr, hPr, hF⟩ :=
    hmap _ _ (holdsForGenericPath_orbitSigns_square (hasHatSquareZero (hadm.pair hil)) _ hG')
      (holdsForGenericPath_orbitSigns_square (hasHatSquareZero (hadm.pair hij)) _ hG) _
      (inter_mem hO hO')
  obtain ⟨K, ⟨hK, R, hR⟩, hone⟩ := hcount J₁ hJ₁.1 J₂ hJ₂.1 J₃ hJ₃.1 p₁ p₂ p₃
    (fun K => Pr K ∧ ∃ T, IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T K) fun T hT => by
    obtain ⟨hne, S, hS, hd, hSP⟩ := hPr T hT
    exact ⟨hne, S, hS, hd, fun K hK => ⟨hSP K hK, T, K.2⟩⟩
  obtain ⟨F, hFne, hFunit, hcomm⟩ := hF K hK
  have hoff : ∀ {i'} {i''}, ∀ p ∈ z, p ∉ (⋃ k, range (N.curve i' k)) ∪ ⋃ k, range (N.curve i'' k) :=
    fun p hp h => h.elim (fun h => hz p hp (mem_iUnion.2 ⟨_, h⟩)) fun h =>
      hz p hp (mem_iUnion.2 ⟨_, h⟩)
  have hfilt := h.isFilteredMap hz Δ hR hFne
  have hT' : ∀ x v, F (single x 1) v ≠ 0 → T x.1 v.1 := fun x v hxv => by
    obtain ⟨f, hf, hfw, hnn, -⟩ := h.exists_domain Δ hR (hFne x v hxv)
    exact hT _ _ f hf hfw hnn
  have hQ' : ∀ v v', hatSigned o' J₃ (single v 1) v' ≠ 0 → Q v.1 v'.1 := fun v v' hv => by
    obtain ⟨φ, f, hf, hfw, hnn⟩ := exists_domain_of_hatSigned_ne_zero _ p₃ o' hv
    exact hQ _ _ φ f hf hfw hnn
  have hunit' := fun m => hunit ⟨hJ₃.2, p₃⟩ hs' m
  refine ⟨J₁, J₃, hg, hg', fun U hU m => ?_⟩
  refine nonempty_levels_equiv_of_matching (hsq o) (hsq' o') hcomm
    (((Equiv.Set.univ _).sumCongr (Equiv.refl _)).trans (e.trans (Equiv.Set.univ _).symm))
    (fun x => hFunit x _ (hone x.1)) hunit' (fun p hp => ?_)
    (P.isFilteredMap_hatSigned hoff o p₁) (P'.isFilteredMap_hatSigned hoff o' p₃) hfilt
    (fun x hx => ?_) (fun m hm => ?_) hU m
  · refine acyclic (fun x => hT' ⟨x, mem_univ _⟩ ⟨_, mem_univ _⟩ (hFunit _ _ (hone x)).ne_zero)
      (fun m => hQ' _ _ (hunit' m).ne_zero) (Sum.map Subtype.val id p)
      (hp.lift _ fun p q h => ⟨fun hpq => h.1
        (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ hpq), ?_⟩)
    rcases p with x | m <;> rcases q with y | m'
    exacts [hT' _ _ h.2, hT' _ _ h.2, hQ' _ _ h.2, hQ' _ _ h.2]
  · refine ge_of_eq ?_
    rcases htriangle x.1 with ⟨ψ, f, hψ, hf, h0⟩ | h0
    · exact h.alexander_eq hψ hf h0 hx
    · obtain ⟨f, hf, hfw, hnn, -, hA⟩ := h.exists_domain (x := x.1) (v := e (.inl x.1)) Δ hR
        (nonempty_of_ncard_ne_zero ((hone x.1).trans_ne one_ne_zero))
      rw [Finset.sum_eq_zero fun p hp => h0 f hf hfw hnn p hp, sub_zero] at hA
      exact (hA hx).2
  · refine le_of_eq ?_
    rcases hdisk m with ⟨φ, f, hf, h0⟩ | h0
    · exact P'.alexander_eq hf h0 hm
    · obtain ⟨φ, f, hf, hfw, hnn⟩ :=
        exists_domain_of_hatSigned_ne_zero _ p₃ o' (hunit' m).ne_zero
      exact P'.alexander_eq hf (fun p hp => hp.elim (hfw p) (h0 φ f hf hfw hnn p)) hm

end ComparisonTheorems.HatHomology

end
