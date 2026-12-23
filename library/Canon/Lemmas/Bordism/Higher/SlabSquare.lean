import Canon.Lemmas.Bordism.Higher.SlabClass

/-!
# Squares of slabs

A family of slabs over an interval, in which the two levels stay regular, gives a commuting square:
the slab at the start followed by the track of its upper level is the track of its lower level
followed by the slab at the end. The tracks are diffeomorphisms.

## Main results

* `HigherBord.SlabFamily.exists_side`: the tracks of the two levels are diffeomorphisms.
* `HigherBord.SlabFamily.comp_eq_comp`: the square commutes.
-/

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace HigherBord

open Unoriented.BordismB (ClosedManifold)
open Unoriented (BordismB)

/-- A map into a vector space is an immersion if its composite with a smooth map is one. -/
theorem injective_mfderiv_of_comp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {a : X → V} {g : V → V'} {e : X → V'}
    (ha : ContMDiff I 𝓘(ℝ, V) ∞ a) (hg : ContDiff ℝ ∞ g) (h : ∀ x, g (a x) = e x) {x : X}
    (he : Injective (mfderiv I 𝓘(ℝ, V') e x)) : Injective (mfderiv I 𝓘(ℝ, V) a x) := by
  rw [← show g ∘ a = e from funext h, mfderiv_comp x (hg.contMDiff.mdifferentiableAt (by simp))
    (ha.mdifferentiableAt (by simp))] at he
  exact Injective.of_comp he

variable {k r : ℕ}

/-- A family `T` of subsets of `ℝ^r × ℝ` over the line, which is near the part with level and
parameter in `[0, 1]` a compact manifold submersed onto the line, also along its levels `0`
and `1`. -/
structure SlabFamily (T : Set (((Fin r → ℝ) × ℝ) × ℝ)) : Prop where
  isCompact : IsCompact {y ∈ T | y.1.2 ∈ Icc (0 : ℝ) 1 ∧ y.2 ∈ Icc (0 : ℝ) 1}
  equation : ∀ y ∈ T, y.1.2 ∈ Icc (0 : ℝ) 1 → y.2 ∈ Icc (0 : ℝ) 1 →
    ∃ (c : ℕ) (F : ((Fin r → ℝ) × ℝ) × ℝ → Fin c → ℝ), IsLocalEquation T y F
  lift : ∀ y ∈ T, y.1.2 ∈ Icc (0 : ℝ) 1 → y.2 ∈ Icc (0 : ℝ) 1 →
    ∃ (L : ((Fin r → ℝ) × ℝ) × ℝ → ((Fin r → ℝ) × ℝ) × ℝ) (U : Set (((Fin r → ℝ) × ℝ) × ℝ)),
      IsOpen U ∧ y ∈ U ∧ ContDiffOn ℝ ∞ L U ∧ ∀ z ∈ U,
        (z ∈ T → IsTangent T z (L z) ∧ (L z).2 = 1) ∧ (y.1.2 ∉ Ioo (0 : ℝ) 1 → (L z).1.2 = 0)

namespace SlabFamily

variable {T : Set (((Fin r → ℝ) × ℝ) × ℝ)}

/-- The slabs of a family are carried along by diffeomorphisms that keep the levels. -/
theorem exists_isotopy (hT : SlabFamily T) :
    ∃ Θ Ξ : ℝ → (Fin r → ℝ) × ℝ → (Fin r → ℝ) × ℝ,
      ContDiff ℝ ∞ (fun p : ℝ × ((Fin r → ℝ) × ℝ) => Θ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ((Fin r → ℝ) × ℝ) => Ξ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ u x, Ξ u (Θ u x) = x) ∧ (∀ u x, Θ u (Ξ u x) = x) ∧
      (∀ u x, ((Θ u x).2 = 0 ↔ x.2 = 0) ∧ ((Θ u x).2 = 1 ↔ x.2 = 1) ∧
        ((Θ u x).2 ∈ Icc (0 : ℝ) 1 ↔ x.2 ∈ Icc (0 : ℝ) 1)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, x.2 ∈ Icc (0 : ℝ) 1 → ((Θ u x, u) ∈ T ↔ (x, 0) ∈ T) :=
  exists_slab_isotopy (ℓ := ContinuousLinearMap.snd ℝ (Fin r → ℝ) ℝ) hT.isCompact
    (fun y hy => hT.equation y hy.1 hy.2.1 hy.2.2) fun y hy => hT.lift y hy.1 hy.2.1 hy.2.2

variable {M₀ N₀ M₁ N₁ : ClosedManifold k} {Θ Ξ : ℝ → (Fin r → ℝ) × ℝ → (Fin r → ℝ) × ℝ} {c : ℝ}

/-- The track of a level that an isotopy keeps is the class of a diffeomorphism. -/
theorem exists_side_of_isotopy (hΘ : ContDiff ℝ ∞ fun p : ℝ × ((Fin r → ℝ) × ℝ) => Θ p.1 p.2)
    (hΞ : ContDiff ℝ ∞ fun p : ℝ × ((Fin r → ℝ) × ℝ) => Ξ p.1 p.2) (h0 : ∀ x, Θ 0 x = x)
    (hΞΘ : ∀ u x, Ξ u (Θ u x) = x) (hΘΞ : ∀ u x, Θ u (Ξ u x) = x)
    (hc : ∀ u x, (Θ u x).2 = c ↔ x.2 = c)
    (hT : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, x.2 = c → ((Θ u x, u) ∈ T ↔ (x, 0) ∈ T))
    {e₀ : M₀.carrier → Fin r → ℝ} (he₀ : IsPlaced {x | ((x, c), (0 : ℝ)) ∈ T} e₀)
    {e₁ : M₁.carrier → Fin r → ℝ} (he₁ : IsPlaced {x | ((x, c), (1 : ℝ)) ∈ T} e₁) :
    ∃ φ : M₀.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ M₁.carrier, (∀ x, Θ 1 (e₀ x, c) = (e₁ (φ x), c)) ∧
      IsSlab {x : (Fin r → ℝ) × ℝ | ((x.1, c), x.2) ∈ T} 0 1 e₀ e₁ (diffeoClass φ) := by
  obtain ⟨⟨he₀s, he₀i, he₀d⟩, he₀r⟩ := he₀
  let a : ℝ → M₀.carrier → Fin r → ℝ := fun t x => (Θ t (e₀ x, c)).1
  have haΘ : ∀ t x, Θ t (e₀ x, c) = (a t x, c) := fun t x => Prod.ext rfl ((hc t _).2 rfl)
  have has : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, Fin r → ℝ) ∞
      fun p : ℝ × M₀.carrier => a p.1 p.2 :=
    contDiff_fst.contMDiff.comp (hΘ.contMDiff.comp (contMDiff_fst.prodMk_space
      ((he₀s.comp contMDiff_snd).prodMk_space contMDiff_const)))
  have hat : ∀ t, ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ (a t) := fun t =>
    has.comp (contMDiff_const.prodMk contMDiff_id)
  have hai : ∀ t, Injective (a t) := fun t x y h => he₀i <| by
    have h' : Θ t (e₀ x, c) = Θ t (e₀ y, c) := by rw [haΘ, haΘ, h]
    have := (hΞΘ t _).symm.trans ((congrArg (Ξ t) h').trans (hΞΘ t _))
    exact congrArg Prod.fst this
  have had : ∀ t x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) (a t) x) := fun t x =>
    injective_mfderiv_of_comp_eq (g := fun p => (Ξ t (p, c)).1) (hat t)
      (contDiff_fst.comp (hΞ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))))
      (fun y => by rw [← haΘ, hΞΘ]) (he₀d x)
  have har : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ((p, c), t) ∈ T ↔ p ∈ range (a t) := fun t ht p => by
    have h1 : (Ξ t (p, c)).2 = c := (hc t _).1 (by rw [hΘΞ])
    have h2 := hT t ht (Ξ t (p, c)) h1
    rw [hΘΞ, show Ξ t (p, c) = ((Ξ t (p, c)).1, c) from Prod.ext rfl h1] at h2
    have h3 : (Ξ t (p, c)).1 ∈ range e₀ ↔ (((Ξ t (p, c)).1, c), (0 : ℝ)) ∈ T := by
      rw [he₀r]
      rfl
    refine h2.trans (h3.symm.trans ⟨fun ⟨x, hx⟩ => ⟨x, ?_⟩, fun ⟨x, hx⟩ => ⟨x, ?_⟩⟩)
    · show (Θ t (e₀ x, c)).1 = p
      rw [hx, show ((Ξ t (p, c)).1, c) = Ξ t (p, c) from Prod.ext rfl h1.symm, hΘΞ]
    · rw [← hx, ← haΘ, hΞΘ]
  have hslab := isSlab_isotopy (T := {x : (Fin r → ℝ) × ℝ | ((x.1, c), x.2) ∈ T}) has
    (fun t _ => hai t) (fun t _ => had t) har
  obtain ⟨φ, hφ⟩ := IsPlaced.exists_diffeo (F := {x | ((x, c), (1 : ℝ)) ∈ T}) (a := a 1) (b := e₁)
    ⟨⟨hat 1, hai 1, had 1⟩, Set.ext fun p => (har 1 (by simp) p).symm⟩ he₁
  refine ⟨φ, fun x => by rw [haΘ, hφ], ?_⟩
  have h := hslab.relabelOut φ hφ
  rw [Category.id_comp, show a 0 = e₀ from funext fun x => congrArg Prod.fst (h0 _)] at h
  exact h

/-- The tracks of the levels `0` and `1` of a family are classes of diffeomorphisms. -/
theorem exists_side (hT : SlabFamily T) (hc : c = 0 ∨ c = 1)
    {e₀ : M₀.carrier → Fin r → ℝ} (he₀ : IsPlaced {x | ((x, c), (0 : ℝ)) ∈ T} e₀)
    {e₁ : M₁.carrier → Fin r → ℝ} (he₁ : IsPlaced {x | ((x, c), (1 : ℝ)) ∈ T} e₁) :
    ∃ φ : M₀.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ M₁.carrier,
      IsSlab {x : (Fin r → ℝ) × ℝ | ((x.1, c), x.2) ∈ T} 0 1 e₀ e₁ (diffeoClass φ) := by
  obtain ⟨Θ, Ξ, hΘ, hΞ, h0, hΞΘ, hΘΞ, hlev, hmem⟩ := hT.exists_isotopy
  have hcI : c ∈ Icc (0 : ℝ) 1 := by
    rcases hc with rfl | rfl <;> simp
  have hc' : ∀ u x, (Θ u x).2 = c ↔ x.2 = c := fun u x => by
    rcases hc with rfl | rfl
    exacts [(hlev u x).1, (hlev u x).2.1]
  obtain ⟨φ, -, hφ⟩ := exists_side_of_isotopy hΘ hΞ h0 hΞΘ hΘΞ hc'
    (fun u hu x hx => hmem u hu x (hx ▸ hcI)) he₀ he₁
  exact ⟨φ, hφ⟩

/-- **Squares of slabs commute.** -/
theorem comp_eq_comp (hT : SlabFamily T)
    {d₀ : M₀.carrier → Fin r → ℝ} (hd₀ : IsPlaced {x | ((x, (0 : ℝ)), (0 : ℝ)) ∈ T} d₀)
    {e₀ : N₀.carrier → Fin r → ℝ} (he₀ : IsPlaced {x | ((x, (1 : ℝ)), (0 : ℝ)) ∈ T} e₀)
    {d₁ : M₁.carrier → Fin r → ℝ} (hd₁ : IsPlaced {x | ((x, (0 : ℝ)), (1 : ℝ)) ∈ T} d₁)
    {e₁ : N₁.carrier → Fin r → ℝ} (he₁ : IsPlaced {x | ((x, (1 : ℝ)), (1 : ℝ)) ∈ T} e₁)
    {f₀ : M₀ ⟶ N₀} (hf₀ : IsSlab {x | (x, (0 : ℝ)) ∈ T} 0 1 d₀ e₀ f₀)
    {f₁ : M₁ ⟶ N₁} (hf₁ : IsSlab {x | (x, (1 : ℝ)) ∈ T} 0 1 d₁ e₁ f₁)
    {g₀ : M₀ ⟶ M₁} (hg₀ : IsSlab {x | ((x.1, (0 : ℝ)), x.2) ∈ T} 0 1 d₀ d₁ g₀)
    {g₁ : N₀ ⟶ N₁} (hg₁ : IsSlab {x | ((x.1, (1 : ℝ)), x.2) ∈ T} 0 1 e₀ e₁ g₁) :
    f₀ ≫ g₁ = g₀ ≫ f₁ := by
  obtain ⟨Θ, Ξ, hΘ, hΞ, h0, hΞΘ, hΘΞ, hlev, hmem⟩ := hT.exists_isotopy
  obtain ⟨φ, hφ, hφs⟩ := exists_side_of_isotopy hΘ hΞ h0 hΞΘ hΘΞ (fun u x => (hlev u x).1)
    (fun u hu x hx => hmem u hu x (by rw [hx]; simp)) hd₀ hd₁
  obtain ⟨ψ, hψ, hψs⟩ := exists_side_of_isotopy hΘ hΞ h0 hΞΘ hΘΞ (fun u x => (hlev u x).2.1)
    (fun u hu x hx => hmem u hu x (by rw [hx]; simp)) he₀ he₁
  obtain rfl : g₀ = diffeoClass φ := hg₀.unique hφs rfl (fun _ => rfl) fun _ => rfl
  obtain rfl : g₁ = diffeoClass ψ := hg₁.unique hψs rfl (fun _ => rfl) fun _ => rfl
  have hΘ1 : ContDiff ℝ ∞ (Θ 1) := hΘ.comp (contDiff_const.prodMk contDiff_id)
  have hΞ1 : ContDiff ℝ ∞ (Ξ 1) := hΞ.comp (contDiff_const.prodMk contDiff_id)
  have hf : IsSlab {x | (x, (1 : ℝ)) ∈ T} 0 1 (d₁ ∘ φ) (e₁ ∘ ψ) f₀ := by
    obtain ⟨W, J, ⟨⟨hJ, hJi, hJd⟩, hJr, hJ0, hJ1⟩, rfl⟩ := hf₀
    have hs := hΘ1.contMDiff.comp hJ
    refine ⟨W, Θ 1 ∘ J, ⟨⟨hs, fun x y h => hJi ?_, fun x =>
      injective_mfderiv_of_comp_eq hs hΞ1 (fun y => hΞΘ 1 (J y)) (hJd x)⟩, ?_, fun x => ?_,
      fun x => ?_⟩, rfl⟩
    · exact (hΞΘ 1 _).symm.trans ((congrArg (Ξ 1) h).trans (hΞΘ 1 _))
    · rw [range_comp, hJr]
      refine Set.ext fun y => ⟨?_, fun ⟨h, h'⟩ => ⟨Ξ 1 y, ⟨?_, ?_⟩, hΘΞ 1 y⟩⟩
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨(hmem 1 (by simp) x hx').2 hx, (hlev 1 x).2.2.2 hx'⟩
      · have h2 : (Ξ 1 y).2 ∈ Icc (0 : ℝ) 1 := (hlev 1 _).2.2.1 (by rwa [hΘΞ])
        refine (hmem 1 (by simp) _ h2).1 ?_
        rw [hΘΞ]
        exact h
      · exact (hlev 1 _).2.2.1 (by rwa [hΘΞ])
    · exact (congrArg (Θ 1) (hJ0 x)).trans (hφ x)
    · exact (congrArg (Θ 1) (hJ1 x)).trans (hψ x)
  exact (hf.relabelOut ψ fun _ => rfl).unique (hf₁.relabelIn φ fun _ => rfl) rfl (fun _ => rfl)
    fun _ => rfl

end SlabFamily

end HigherBord
