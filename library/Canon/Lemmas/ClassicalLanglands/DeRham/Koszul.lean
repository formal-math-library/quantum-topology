import Canon.Lemmas.ClassicalLanglands.DeRham.Coordinates
import Canon.Lemmas.ClassicalLanglands.Koszul.Coordinates
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits

/-!
# The de Rham complex in a commuting frame is an iterated cone

Let `b` be a basis of a Lie–Rinehart ring `L` over `A` with commuting elements and `N` a module
with a flat connection. The `p`-forms with values in `N` are the degree `p - n` of the iterated
cone of the covariant derivatives along `b`, compatibly with the differentials.

## Main results

* `CochainComplex.koszulProj_eq_zero`: coordinates of the wrong size vanish.
* `ClassicalLanglands.DeRhamForm.formKoszulEquiv`: the identification in each degree.
* `ClassicalLanglands.DeRhamForm.formKoszulEquiv_diff`: it commutes with the differentials.
-/

universe w v u

noncomputable section

open CategoryTheory Limits

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]
  {N : C}

/-- The coordinates in degree `m` have `m + n` elements. -/
theorem koszulProj_eq_zero : ∀ (n : ℕ) (f : Fin n → (N ⟶ N))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (m : ℤ) (s : Finset (Fin n)),
    (s.card : ℤ) ≠ m + n → koszulProj n f h m s = 0
  | 0, _, _, m, s, hs => by
    have hm : m ≠ 0 := fun hm => hs (by simp [Subsingleton.elim s ∅, hm])
    exact dif_neg hm
  | n + 1, f, h, m, s, hs => by
    obtain ⟨⟨b, t⟩, rfl⟩ := Finset.finSuccEquiv.symm.surjective s
    have e : (Finset.finSuccEquiv.symm (b, t)).initFin = t :=
      congrArg Prod.snd (Finset.finSuccEquiv.apply_symm_apply (b, t))
    have hc : (Finset.finSuccEquiv.symm (b, t)).card = t.card + if b then 1 else 0 := by
      cases b <;> simp [Finset.finSuccEquiv]
    cases b
    · have h0 := koszulProj_eq_zero n (fun i => f i.castSucc) (fun _ _ => h _ _) (m + 1) t
        (fun h0 => hs (by rw [hc]; push_cast; simp; omega))
      simp only [koszulProj, e, h0]
      simp [Finset.finSuccEquiv]
    · have h0 := koszulProj_eq_zero n (fun i => f i.castSucc) (fun _ _ => h _ _) m t
        (fun h0 => hs (by rw [hc]; push_cast; simp; omega))
      simp only [koszulProj, e, h0]
      simp [Finset.finSuccEquiv]

end CochainComplex

namespace ClassicalLanglands.DeRhamForm

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N] {n : ℕ} (b : Module.Basis (Fin n) A L) (hb : ∀ i j, ⁅b i, b j⁆ = 0)

/-- Sums of morphisms of groups are computed pointwise. -/
theorem grpHom_sum_apply {X Y : AddCommGrpCat.{w}} {I : Type*} (s : Finset I) (g : I → (X ⟶ Y))
    (x : X) : (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi h => rw [Finset.sum_cons, Finset.sum_cons, ← h]; rfl

variable (N) in
/-- The covariant derivative along a vector of the frame. -/
def frameEnd (i : Fin n) : AddCommGrpCat.of N ⟶ AddCommGrpCat.of N :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x : N => ⁅b i, x⁆) (lie_add _))

omit [LieRingModule L A] [Module A N] [LieRinehartRing A L] [IsFlatConnection A L N] in
include hb in
/-- Covariant derivatives along commuting vectors commute. -/
theorem frameEnd_comm (i j : Fin n) :
    frameEnd N b i ≫ frameEnd N b j = frameEnd N b j ≫ frameEnd N b i :=
  AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun (x : N) => by
    change ⁅b j, ⁅b i, x⁆⁆ = ⁅b i, ⁅b j, x⁆⁆
    rw [← sub_eq_zero, ← lie_lie, hb, zero_lie]

/-- The Koszul complex of the covariant derivatives along the frame. -/
abbrev frameKoszul : CochainComplex AddCommGrpCat.{w} ℤ :=
  CochainComplex.koszulComplex n (frameEnd N b) (frameEnd_comm b hb)

/-- The forms of degree `p` are the Koszul complex in degree `p - n`. -/
def formKoszulEquiv {p : ℕ} {m : ℤ} (hm : (p : ℤ) = m + n) :
    (L [⋀^Fin p]→ₗ[A] N) ≃+ (frameKoszul b hb (N := N)).X m where
  toFun θ := ∑ s : Set.powersetCard (Fin n) p,
    CochainComplex.koszulIncl n (frameEnd N b) (frameEnd_comm b hb) m s.1 (formCoords b p θ s)
  invFun x := (formCoords b p).symm fun s =>
    CochainComplex.koszulProj n (frameEnd N b) (frameEnd_comm b hb) m s.1 x
  left_inv θ := by
    rw [LinearEquiv.symm_apply_eq]
    funext s
    rw [map_sum, Finset.sum_eq_single s]
    · exact congr($(CochainComplex.koszulIncl_proj n (frameEnd N b) (frameEnd_comm b hb) m s.1 s.1
        (by rw [Set.powersetCard.mem_iff.1 s.2, hm])) (formCoords b p θ s)).trans (by simp)
    · intro t _ ht
      have e := CochainComplex.koszulIncl_proj n (frameEnd N b) (frameEnd_comm b hb) m t.1 s.1
        (by rw [Set.powersetCard.mem_iff.1 t.2, hm])
      rw [if_neg fun h => ht (Subtype.ext h)] at e
      exact congr($e (formCoords b p θ t))
    · simp
  right_inv x := by
    simp only [LinearEquiv.apply_symm_apply]
    have e := congr($(CochainComplex.sum_koszulProj_incl n (frameEnd N b) (frameEnd_comm b hb) m) x)
    rw [grpHom_sum_apply] at e
    refine Eq.trans ?_ e
    have hsub := Finset.sum_subset (f := fun s : Finset (Fin n) =>
        (CochainComplex.koszulProj n (frameEnd N b) (frameEnd_comm b hb) m s ≫
          CochainComplex.koszulIncl n (frameEnd N b) (frameEnd_comm b hb) m s) x)
      (Finset.subset_univ (Finset.univ.filter fun s : Finset (Fin n) => s.card = p))
      (fun s _ hs => by
        rw [CochainComplex.koszulProj_eq_zero n _ _ m s fun h =>
          hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩), zero_comp]
        rfl)
    refine Eq.trans ?_ hsub
    refine Finset.sum_bij (fun s _ => s.1)
      (fun s _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, Set.powersetCard.mem_iff.1 s.2⟩)
      (fun s _ t _ h => Subtype.ext h)
      (fun s hs => ⟨⟨s, Set.powersetCard.mem_iff.2 (Finset.mem_filter.1 hs).2⟩,
        Finset.mem_univ _, rfl⟩) (fun s _ => rfl)
  map_add' θ θ' := by
    simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]

omit [LieRingModule L A] [LieRinehartRing A L] [IsFlatConnection A L N] in
/-- A coordinate of the form attached to an element. -/
theorem formKoszulEquiv_proj {p : ℕ} {m : ℤ} (hm : (p : ℤ) = m + n) (θ : L [⋀^Fin p]→ₗ[A] N)
    (s : Set.powersetCard (Fin n) p) :
    CochainComplex.koszulProj n (frameEnd N b) (frameEnd_comm b hb) m s.1
      (formKoszulEquiv b hb hm θ) = θ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
  rw [← formCoords_apply]
  exact congrFun ((formCoords b p).symm_apply_eq.1
    ((formKoszulEquiv b hb hm).symm_apply_apply θ)) s

/-- The identification commutes with the differentials. -/
theorem formKoszulEquiv_diff {p : ℕ} {m : ℤ} (hm : (p : ℤ) = m + n)
    (θ : L [⋀^Fin p]→ₗ[A] N) :
    (frameKoszul b hb (N := N)).d m (m + 1) (formKoszulEquiv b hb hm θ) =
      formKoszulEquiv b hb (p := p + 1) (by omega) (diff p θ) := by
  classical
  apply (formKoszulEquiv b hb (N := N) (p := p + 1) (m := m + 1) (by omega)).symm.injective
  rw [AddEquiv.symm_apply_apply]
  apply (formCoords b (p + 1)).injective
  funext t
  change formCoords b (p + 1) ((formCoords b (p + 1)).symm _) t = _
  rw [LinearEquiv.apply_symm_apply, formCoords_apply, diff_apply_comp b hb]
  have e := congr($(CochainComplex.koszul_d_proj n (frameEnd N b) (frameEnd_comm b hb) m t.1)
    (formKoszulEquiv b hb hm θ))
  refine e.trans ?_
  rw [grpHom_sum_apply]
  have ht : t.1.card = p + 1 := Set.powersetCard.mem_iff.1 t.2
  let o := t.1.orderEmbOfFin ht
  refine (Finset.sum_bij (fun j _ => o j) (fun j _ => t.1.orderEmbOfFin_mem ht j)
    (fun j _ l _ h => o.injective h) (fun i hi => ?_) fun j _ => ?_).symm
  · obtain ⟨j, hj⟩ : i ∈ Set.range o := by rw [Finset.range_orderEmbOfFin]; exact hi
    exact ⟨j, Finset.mem_univ _, hj⟩
  have hcard : (t.1.erase (o j)).card = p := by
    rw [Finset.card_erase_of_mem (t.1.orderEmbOfFin_mem ht j), ht, Nat.add_sub_cancel]
  let s : Set.powersetCard (Fin n) p := ⟨_, Set.powersetCard.mem_iff.2 hcard⟩
  have hsign : CochainComplex.koszulSign t.1 (o j) = (-1) ^ (j : ℕ) := by
    refine congrArg ((-1 : ℤ) ^ ·) ?_
    rw [← Fin.card_Iio j, ← Finset.card_map o.toEmbedding]
    refine congrArg Finset.card ?_
    ext i
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hi, hlt⟩ => ?_, fun ⟨l, hl, e⟩ => e ▸ ⟨t.1.orderEmbOfFin_mem ht l,
      o.lt_iff_lt.2 hl⟩⟩
    obtain ⟨l, rfl⟩ : i ∈ Set.range o := by rw [Finset.range_orderEmbOfFin]; exact hi
    exact ⟨l, o.lt_iff_lt.1 hlt, rfl⟩
  have hs : (⇑(Set.powersetCard.ofFinEmbEquiv.symm s) : Fin p → Fin n) = o ∘ j.succAbove := by
    refine (Finset.orderEmbOfFin_unique (s := t.1.erase (o j)) hcard (fun l => ?_)
      (o.strictMono.comp j.strictMono_succAbove)).symm
    exact Finset.mem_erase.2 ⟨fun h => Fin.succAbove_ne j l (o.injective h),
      t.1.orderEmbOfFin_mem ht _⟩
  change _ = CochainComplex.koszulSign t.1 (o j) •
    (CochainComplex.koszulProj n (frameEnd N b) (frameEnd_comm b hb) m s.1 ≫ frameEnd N b (o j))
      (formKoszulEquiv b hb hm θ)
  rw [hsign]
  refine congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·) ?_
  change _ = ⁅b (o j), CochainComplex.koszulProj n (frameEnd N b) (frameEnd_comm b hb) m s.1
    (formKoszulEquiv b hb hm θ)⁆
  rw [formKoszulEquiv_proj, hs]
  rfl

end ClassicalLanglands.DeRhamForm

end
