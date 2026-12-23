/-
The homologies of the cables as an exact family.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Degrees
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Zigzag
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.GenFamily
import Canon.Lemmas.PrTensor.GradedVect

/-!
# The family of the cables

The homologies of the cables with the maps of births, deaths and dots satisfy the interchange laws
and the local relations, given the two relations that are not planar: the circle and the neck.

## Main definitions and results

* `FoamCat.KirbyColour.cableFamily`: the family.
* `FoamCat.KirbyColour.isExact_cableFamily`: it is exact.
-/

open CategoryTheory
open scoped Manifold DirectSum

noncomputable section

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  (T : Knot.Tube L) (A : Lasagna.Theory.{0} k 2)
  (x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) (d : (Fin n → ZMod 2) → ℤ × ℤ)

/-- **The family of the cables**: their homologies, a generator acting by its map. -/
abbrev cableFamily : GenFamily (GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) n where
  obj t m p := A.space (framedCable T m) (cableDegree t m p d)
  gen i g a b {t t' m m'} hn hm _ ho p :=
    ModuleCat.ofHom (DirectSum.component k (ℤ × ℤ) (fun q => A.space (framedCable T m') q)
      (cableDegree t' m' p d) ∘ₗ genMap T A x i g a b hn hm (fun j h => (ho j h).2) ∘ₗ
        DirectSum.lof k (ℤ × ℤ) (fun q => A.space (framedCable T m) q) (cableDegree t m p d))

variable {t t₁ t₂ t₃ : Fin n → ℤ} {m m₁ m₂ m₃ : Fin n → ℕ} {i j : Fin n}
  {g g' : DottedTLGen} {a b c e : ℕ}

/-- The map of the family is the map of the generator on the summand of a tuple. -/
theorem genMap_of_cableFamily (hn hm hd ho) (p : ℤ × ℤ)
    (v : A.space (framedCable T m) (cableDegree t m p d)) :
    genMap T A x i g a b hn hm (fun j h => (ho j h).2)
        (DirectSum.of (fun q => A.space (framedCable T m) q) _ v) =
      DirectSum.of (fun q => A.space (framedCable T m₁) q) (cableDegree t₁ m₁ p d)
        (((cableFamily T A x d).gen (t := t) (t' := t₁) (m := m) (m' := m₁)
          i g a b hn hm hd ho p).hom v) := by
  obtain ⟨w, hw⟩ := exists_genMap_of T A x d i g a b hn hm hd ho p v
  rw [hw]
  refine congrArg _ ?_
  simp only [cableFamily, ModuleCat.hom_ofHom, LinearMap.comp_apply, DirectSum.lof_eq_of, hw]
  exact (DirectSum.component.lof_self k (M := fun q => A.space (framedCable T m₁) q) _ w).symm

/-- A composite in the family is the composite of the maps. -/
theorem genMap_comp_of (hn hm hd ho hn₁ hm₁ hd₁ ho₁) (p : ℤ × ℤ)
    (v : A.space (framedCable T m) (cableDegree t m p d)) :
    DirectSum.of (fun q => A.space (framedCable T m₂) q) (cableDegree t₂ m₂ p d)
        ((((cableFamily T A x d).gen (t := t) (t' := t₁) (m := m) (m' := m₁)
            i g a b hn hm hd ho ≫
          (cableFamily T A x d).gen (t := t₁) (t' := t₂) (m := m₁) (m' := m₂)
            j g' c e hn₁ hm₁ hd₁ ho₁) p).hom v) =
      genMap T A x j g' c e hn₁ hm₁ (fun l h => (ho₁ l h).2)
        (genMap T A x i g a b hn hm (fun l h => (ho l h).2)
          (DirectSum.of (fun q => A.space (framedCable T m) q) _ v)) := by
  rw [genMap_of_cableFamily T A x d hn hm hd ho, genMap_of_cableFamily T A x d hn₁ hm₁ hd₁ ho₁]
  rfl

variable {g₁ g₁' : DottedTLGen} {i₁ j₁ : Fin n} {a₁ b₁ c₁ e₁ : ℕ}

/-- Equal composites of maps give equal composites in the family. -/
theorem gen_comp_eq (hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho' hn₂ hm₂ hd₂ ho₂)
    (h : genMap T A x j g' c e hn₁ hm₁ (fun l h => (ho₁ l h).2) ∘ₗ
        genMap T A x i g a b hn hm (fun l h => (ho l h).2) =
      genMap T A x j₁ g₁' c₁ e₁ hn₂ hm₂ (fun l h => (ho₂ l h).2) ∘ₗ
        genMap T A x i₁ g₁ a₁ b₁ hn' hm' (fun l h => (ho' l h).2)) :
    (cableFamily T A x d).gen (t := t) (t' := t₁) (m := m) (m' := m₁) i g a b hn hm hd ho ≫
        (cableFamily T A x d).gen (t' := t₂) (m' := m₂) j g' c e hn₁ hm₁ hd₁ ho₁ =
      (cableFamily T A x d).gen (t' := t₃) (m' := m₃) i₁ g₁ a₁ b₁ hn' hm' hd' ho' ≫
        (cableFamily T A x d).gen j₁ g₁' c₁ e₁ hn₂ hm₂ hd₂ ho₂ := by
  funext p
  ext v
  refine DirectSum.of_injective (β := fun q => A.space (framedCable T m₂) q) _ ?_
  rw [genMap_comp_of, genMap_comp_of]
  exact LinearMap.congr_fun h _

variable [CharZero k]

/-- **The family of the cables is exact**, given the circle and the neck. -/
theorem isExact_cableFamily (hA : A.IsKhRTwo)
    (hcircle : ∀ {m m' : Fin n → ℕ} {i : Fin n} {j : ℕ} (hj : j ≤ m i) (hm : addPair m i = m'),
      deathMap A T hj hm ∘ₗ birthMap A T hj hm = (2 : k) • LinearMap.id)
    (hneck : ∀ {m m' : Fin n → ℕ} {i : Fin n} {j : ℕ} (hj : j ≤ m i) (hm : addPair m i = m')
      (h₀ : j < m' i) (h₁ : j + 1 < m' i),
      parallelDot T A ⟨i, ⟨j, h₀⟩⟩ x + parallelDot T A ⟨i, ⟨j + 1, h₁⟩⟩ x =
        (birthMap A T hj hm ∘ₗ deathMap A T hj hm) ∘ₗ parallelDot T A ⟨i, ⟨j, h₀⟩⟩ x +
          parallelDot T A ⟨i, ⟨j, h₀⟩⟩ x ∘ₗ (birthMap A T hj hm ∘ₗ deathMap A T hj hm)) :
    (cableFamily T A x d).IsExact k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- interchange
  · intro i g g' a q b t t₁ t₂ t₃ m m₁ m₂ m₃ hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho' hn₂ hm₂
      hd₂ ho₂
    exact gen_comp_eq T A x d hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho' hn₂ hm₂ hd₂ ho₂
      (genMap_comm T A x Even.zero g g' (.inr ⟨q, rfl, rfl, rfl⟩) _ _ _ _ _ _ _ _ _ _ _ _)
  -- comm
  · intro i j hij g g' a b c e t t₁ t₂ t₃ m m₁ m₂ m₃ hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho'
      hn₂ hm₂ hd₂ ho₂
    exact gen_comp_eq T A x d hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho' hn₂ hm₂ hd₂ ho₂
      (genMap_comm T A x Even.zero g g' (.inl ⟨hij, rfl⟩) _ _ _ _ _ _ _ _ _ _ _ _)
  -- zigzag
  · intro i a b t m m' hn hm hd ho hn' hm' hd' ho'
    funext p
    ext v
    refine DirectSum.of_injective (β := fun q => A.space (framedCable T m) q) _ ?_
    rw [genMap_comp_of]
    obtain rfl := addPair_eq_of_place hn hm fun l h => (ho l h).2
    have hj : a ≤ m i := by
      have h0 := hn
      simp only [DottedTLGen.dom] at h0
      omega
    have hj' : a + 1 ≤ m i := by
      have h0 := hn
      simp only [DottedTLGen.dom] at h0
      omega
    rw [genMap_cup T A x hn hm (fun l h => (ho l h).2) hj rfl,
      genMap_cap T A x hn' hm' (fun l h => (ho' l h).2) hj' rfl]
    rw [← LinearMap.comp_apply, deathMap_comp_birthMap_succ A T hj hj' rfl, LinearMap.id_apply]
    rfl
  -- zigzag'
  · intro i a b t m m' hn hm hd ho hn' hm' hd' ho'
    funext p
    ext v
    refine DirectSum.of_injective (β := fun q => A.space (framedCable T m) q) _ ?_
    rw [genMap_comp_of]
    obtain rfl := addPair_eq_of_place hn hm fun l h => (ho l h).2
    have hj : a ≤ m i := by
      have h0 := hn
      simp only [DottedTLGen.dom] at h0
      omega
    have hj' : a + 1 ≤ m i := by
      have h0 := hn
      simp only [DottedTLGen.dom] at h0
      omega
    rw [genMap_cup T A x hn hm (fun l h => (ho l h).2) hj' rfl,
      genMap_cap T A x hn' hm' (fun l h => (ho' l h).2) hj rfl]
    rw [← LinearMap.comp_apply, deathMap_succ_comp_birthMap A T hj hj' rfl, LinearMap.id_apply]
    rfl
  -- circle
  · intro i a b t m m' hn hm hd ho hn' hm' hd' ho'
    funext p
    ext v
    refine DirectSum.of_injective (β := fun q => A.space (framedCable T m) q) _ ?_
    rw [genMap_comp_of]
    obtain rfl := addPair_eq_of_place hn hm fun l h => (ho l h).2
    have hj : a ≤ m i := by
      have h0 := hn
      simp only [DottedTLGen.dom] at h0
      omega
    rw [genMap_cup T A x hn hm (fun l h => (ho l h).2) hj rfl,
      genMap_cap T A x hn' hm' (fun l h => (ho' l h).2) hj rfl, ← LinearMap.comp_apply,
      hcircle hj rfl, LinearMap.smul_apply, LinearMap.id_apply, ← DirectSum.of_smul]
    rfl
  -- dotCap
  · intro i a b t t' m m' hn hm hd ho hn' hm' hd' ho' hn₃ hm₃ hd₃ ho₃
    refine gen_comp_eq T A x d hn hm hd ho hn₃ hm₃ hd₃ ho₃ hn' hm' hd' ho' hn₃ hm₃ hd₃ ho₃ ?_
    obtain rfl := addPair_eq_of_place hm₃ hn₃ fun l h => (ho₃ l h).2.symm
    have hj : a ≤ m' i := by
      have h0 := hm₃
      simp only [DottedTLGen.cod] at h0
      omega
    exact deathMap_comp_parallelDot_pair T A hj x
  -- dotCup
  · intro i a b t t' m m' hn hm hd ho hn' hm' hd' ho' hn₃ hm₃ hd₃ ho₃
    refine gen_comp_eq T A x d hn₃ hm₃ hd₃ ho₃ hn hm hd ho hn₃ hm₃ hd₃ ho₃ hn' hm' hd' ho' ?_
    obtain rfl := addPair_eq_of_place hn₃ hm₃ fun l h => (ho₃ l h).2
    have hj : a ≤ m i := by
      have h0 := hn₃
      simp only [DottedTLGen.dom] at h0
      omega
    exact parallelDot_pair_comp_birthMap T A hj Even.zero x
  -- dotSq
  · intro i a b t t' t'' m hn hm hd ho hn' hm' hd' ho'
    funext p
    ext v
    refine DirectSum.of_injective (β := fun q => A.space (framedCable T m) q) _ ?_
    rw [genMap_comp_of]
    have ha : a < m i := by
      have h0 := hn
      simp only [DottedTLGen.dom] at h0
      omega
    rw [genMap_dot T A x hn hm (fun l h => (ho l h).2) ha, ← LinearMap.comp_apply,
      parallelDot_comp_self T A hA _ x x, LinearMap.zero_apply]
    exact (map_zero _).symm
  -- neck
  · intro i a b t t' m m' hn hm hd ho hn' hm' hd' ho' hn₃ hm₃ hd₃ ho₃ hn₄ hm₄ hd₄ ho₄ hn₅ hm₅ hd₅
      ho₅ hn₆ hm₆ hd₆ ho₆
    funext p
    ext v
    refine DirectSum.of_injective (β := fun q => A.space (framedCable T m) q) _ ?_
    have hlhs : ∀ {f f' : (cableFamily T A x d).obj t m ⟶ (cableFamily T A x d).obj t' m},
        DirectSum.of (fun q => A.space (framedCable T m) q) (cableDegree t' m p d)
          (((f + f') p).hom v) =
        DirectSum.of (fun q => A.space (framedCable T m) q) _ ((f p).hom v) +
          DirectSum.of (fun q => A.space (framedCable T m) q) _ ((f' p).hom v) := fun {f f'} =>
      map_add _ _ _
    rw [hlhs, hlhs]
    have hthree : ∀ {g₁ g₂ g₃ : DottedTLGen} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} {s₁ s₂ : Fin n → ℤ}
        {l₁ l₂ : Fin n → ℕ} (q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ u₁ u₂ u₃ u₄),
        DirectSum.of (fun q => A.space (framedCable T m) q) (cableDegree t' m p d)
          ((((cableFamily T A x d).gen (t := t) (t' := s₁) (m := m) (m' := l₁) i g₁ a₁ b₁
            q₁ q₂ q₃ q₄ ≫ (cableFamily T A x d).gen (t' := s₂) (m' := l₂) i g₂ a₂ b₂
              r₁ r₂ r₃ r₄ ≫ (cableFamily T A x d).gen (t' := t') (m' := m) i g₃ a₃ b₃
                u₁ u₂ u₃ u₄) p).hom v) =
        genMap T A x i g₃ a₃ b₃ u₁ u₂ (fun l h => (u₄ l h).2)
          (genMap T A x i g₂ a₂ b₂ r₁ r₂ (fun l h => (r₄ l h).2)
            (genMap T A x i g₁ a₁ b₁ q₁ q₂ (fun l h => (q₄ l h).2)
              (DirectSum.of (fun q => A.space (framedCable T m) q) _ v))) := by
      intro g₁ g₂ g₃ a₁ b₁ a₂ b₂ a₃ b₃ s₁ s₂ l₁ l₂ q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ u₁ u₂ u₃ u₄
      rw [genMap_of_cableFamily T A x d q₁ q₂ q₃ q₄, genMap_of_cableFamily T A x d r₁ r₂ r₃ r₄,
        genMap_of_cableFamily T A x d u₁ u₂ u₃ u₄]
      rfl
    rw [hthree, hthree, ← genMap_of_cableFamily T A x d hn hm hd ho,
      ← genMap_of_cableFamily T A x d hn' hm' hd' ho']
    have hj : a ≤ m' i := by
      have h0 := hm₅
      simp only [DottedTLGen.cod] at h0
      omega
    exact LinearMap.congr_fun
      (hneck hj (addPair_eq_of_place hm₅ hn₅ fun l h => (ho₅ l h).2.symm) _ _) _

end FoamCat.KirbyColour

end
