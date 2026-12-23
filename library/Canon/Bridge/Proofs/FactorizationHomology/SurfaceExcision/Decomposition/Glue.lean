/-
Properties of surfaces that are inherited by collar-gluings, read on topological models.
-/
import Canon.FactorizationHomology.SurfaceExcision
import Canon.FactorizationHomology.SurfacePreimage
import Canon.Lemmas.Surface.DiscBoundaryArcs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.IntermediateValue

/-!
# Collar-gluings on topological models

A property of framed or oriented surfaces that holds on the contractible surfaces, passes from
the members of a finite clopen partition to the whole and passes from the preimages of the
disc-like open subsets of `[-1, 1]` under a trivialised collar-gluing to the surface is closed
under decomposition. A space is built by collar-gluings when every such property holds on every
surface homeomorphic to it; this depends on the space only up to homeomorphism, which lets the
decompositions be made on topological models.

## Main results

* `FactorizationHomology.IsCollarBuilt.of_contractible`
* `FactorizationHomology.IsCollarBuilt.congr`
* `FactorizationHomology.IsCollarBuilt.of_partition`
* `FactorizationHomology.IsCollarBuilt.of_gluing`: it is enough that the two pieces and the
  product of the curve with the line are built by collar-gluings.
-/

universe u v w

open Set TopologicalSpace

noncomputable section

namespace FactorizationHomology

/-- A property of surfaces of the kind `s` is closed under decomposition. -/
structure IsDecompositionClosed {s : Bool} (P : Surface.{u} s → Prop) : Prop where
  contractible : ∀ M : Surface.{u} s, ContractibleSpace M → P M
  partition : ∀ (M : Surface.{u} s) (n : ℕ) (U : Fin n → Opens M),
    Pairwise (Function.onFun Disjoint fun i => (U i : Set M)) → (⋃ i, (U i : Set M)) = univ →
      (∀ i, P (M.restrict (U i))) → P M
  gluing : ∀ (M : Surface.{u} s) (f : C(M, ℝ)) (hf : M.IsCollarGluing f) (Y : Type u)
    [TopologicalSpace Y] (g : M.collar hf ≃ₜ Y × ℝ), M.IsCollarTrivialization f g →
      (∀ U : {U : Set ℝ // IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) U},
        P (M.restrict (M.preimageOpens f hf.1 U))) → P M

/-- The space `X` is built by collar-gluings from contractible surfaces: every property of
surfaces that is closed under decomposition holds on the surfaces homeomorphic to `X`. -/
def IsCollarBuilt (s : Bool) (X : Type v) [TopologicalSpace X] : Prop :=
  ∀ P : Surface.{u} s → Prop, IsDecompositionClosed P →
    ∀ M : Surface.{u} s, Nonempty (M ≃ₜ X) → P M

/-! ### Reparametrising one side of a collar -/

/-- An open interval of the line is homeomorphic to the line. -/
theorem nonempty_homeomorph_real_of_ordConnected {V : Set ℝ} (ho : IsOpen V)
    (hc : V.OrdConnected) (hne : V.Nonempty) : Nonempty (V ≃ₜ ℝ) := by
  have he : Topology.IsOpenEmbedding Real.arctan :=
    ((isOpen_Ioo.isOpenEmbedding_subtypeVal).comp
      Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding :)
  set W := Real.arctan '' V with hW
  have hWo : IsOpen W := he.isOpenMap _ ho
  have hWp : IsConnected W :=
    ⟨hne.image _, hc.isPreconnected.image _ Real.continuous_arctan.continuousOn⟩
  have hWb : W ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rintro _ ⟨t, -, rfl⟩
    exact ⟨(Real.arctan_mem_Ioo t).1.le, (Real.arctan_mem_Ioo t).2.le⟩
  have hbb : BddBelow W := (bddBelow_Icc).mono hWb
  have hba : BddAbove W := (bddAbove_Icc).mono hWb
  have heq : W = Ioo (sInf W) (sSup W) := by
    refine subset_antisymm (fun x hx => ⟨?_, ?_⟩) (hWp.Ioo_csInf_csSup_subset hbb hba)
    · obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds' (hWo.mem_nhds hx) (sub_one_lt x)
      exact (csInf_le hbb (hsub ⟨(by linarith [ha.2] : a < (a + x) / 2),
        (by linarith [ha.2] : (a + x) / 2 ≤ x)⟩)).trans_lt (by linarith [ha.2])
    · obtain ⟨a, ha, hsub⟩ := exists_Ico_subset_of_mem_nhds' (hWo.mem_nhds hx) (lt_add_one x)
      exact lt_of_lt_of_le (show x < (x + a) / 2 by linarith [ha.1])
        (le_csSup hba (hsub ⟨(by linarith [ha.1] : x ≤ (x + a) / 2),
          (by linarith [ha.1] : (x + a) / 2 < a)⟩))
  have hlt : sInf W < sSup W := by
    obtain ⟨x, hx⟩ := hne.image Real.arctan
    exact ((heq ▸ hx : x ∈ Ioo (sInf W) (sSup W)).1).trans
      (heq ▸ hx : x ∈ Ioo (sInf W) (sSup W)).2
  have : V ≃ₜ W := he.isEmbedding.homeomorphImage V
  obtain ⟨φ⟩ := Surface.DiscBoundary.nonempty_homeomorph_Ioo hlt
  exact ⟨(this.trans (Homeomorph.setCongr heq)).trans φ⟩

/-- The map of the half-line `(-∞, τ)` onto the line that fixes the numbers up to `τ - 1`. -/
def stretchUp (τ t : ℝ) : ℝ :=
  if t ≤ τ - 1 then t else τ - 1 + (t - (τ - 1)) / (τ - t)

/-- The map of the line into the half-line `(-∞, τ)` that fixes the numbers up to `τ - 1`. -/
def squeezeUp (τ t : ℝ) : ℝ :=
  if t ≤ τ - 1 then t else τ - 1 + (t - (τ - 1)) / (1 + (t - (τ - 1)))

theorem squeezeUp_lt (τ t : ℝ) : squeezeUp τ t < τ := by
  unfold squeezeUp
  split_ifs with h
  · linarith
  · have h1 : (t - (τ - 1)) / (1 + (t - (τ - 1))) < 1 :=
      (div_lt_one (by linarith)).2 (by linarith)
    linarith

theorem stretchUp_squeezeUp (τ t : ℝ) : stretchUp τ (squeezeUp τ t) = t := by
  unfold squeezeUp
  split_ifs with h
  · rw [stretchUp, if_pos h]
  · have hu : 0 < t - (τ - 1) := by linarith
    have hp : 0 < (t - (τ - 1)) / (1 + (t - (τ - 1))) := div_pos hu (by linarith)
    have hne : 1 + (t - (τ - 1)) ≠ 0 := by linarith
    rw [stretchUp, if_neg (by linarith), add_sub_cancel_left,
      show τ - (τ - 1 + (t - (τ - 1)) / (1 + (t - (τ - 1)))) = 1 / (1 + (t - (τ - 1))) by
        field_simp
        ring]
    field_simp
    ring

theorem squeezeUp_stretchUp {τ t : ℝ} (ht : t < τ) : squeezeUp τ (stretchUp τ t) = t := by
  unfold stretchUp
  split_ifs with h
  · rw [squeezeUp, if_pos h]
  · have hu : 0 < t - (τ - 1) := by linarith
    have hp : 0 < (t - (τ - 1)) / (τ - t) := div_pos hu (by linarith)
    rw [squeezeUp, if_neg (by linarith), add_sub_cancel_left,
      show 1 + (t - (τ - 1)) / (τ - t) = 1 / (τ - t) by
        have : τ - t ≠ 0 := by linarith
        field_simp
        ring]
    have : τ - t ≠ 0 := by linarith
    field_simp
    ring

theorem continuous_squeezeUp (τ : ℝ) : Continuous (squeezeUp τ) := by
  refine continuous_if_le continuous_id continuous_const continuousOn_id ?_ fun t ht => ?_
  · refine continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_const.add (continuousOn_id.sub continuousOn_const)) fun t ht => ?_)
    have : τ - 1 ≤ t := ht
    linarith
  · rw [ht]
    norm_num

theorem continuousOn_stretchUp (τ : ℝ) : ContinuousOn (stretchUp τ) (Iio τ) := by
  have h : stretchUp τ = fun t => if t ≤ τ - 1 then t
      else τ - 1 + (t - (τ - 1)) / (τ - t) := rfl
  rw [h]
  refine ContinuousOn.if (fun t ht => ?_) continuousOn_id ?_
  · have : t ∈ frontier (Iic (τ - 1)) := ht.2
    rw [frontier_Iic] at this
    simp [mem_singleton_iff.1 this]
  · refine continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_const.sub continuousOn_id) fun t ht => ?_)
    exact (sub_pos.2 ht.1).ne'

section Sublevel

variable {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y] (f : C(X, ℝ))
  (g : {x : X // f x ∈ Ioo (-1 : ℝ) 1} ≃ₜ Y × ℝ)

open scoped Classical in
/-- The self-map of `X` that is `κ` in the coordinate of the collar and the identity
elsewhere. -/
def collarMap (κ : ℝ → ℝ) (x : X) : X :=
  if h : f x ∈ Ioo (-1 : ℝ) 1 then (g.symm ((g ⟨x, h⟩).1, κ (g ⟨x, h⟩).2) : X) else x

theorem collarMap_of_mem (κ : ℝ → ℝ) {x : X} (h : f x ∈ Ioo (-1 : ℝ) 1) :
    collarMap f g κ x = (g.symm ((g ⟨x, h⟩).1, κ (g ⟨x, h⟩).2) : X) :=
  dif_pos h

theorem collarMap_of_notMem (κ : ℝ → ℝ) {x : X} (h : f x ∉ Ioo (-1 : ℝ) 1) :
    collarMap f g κ x = x :=
  dif_neg h

variable {f g} {ψ : ℝ ≃o Ioo (-1 : ℝ) 1}
  (hψ : ∀ x : {x : X // f x ∈ Ioo (-1 : ℝ) 1}, f x.1 = ψ (g x).2)

include hψ in
theorem apply_collarMap (κ : ℝ → ℝ) {x : X} (h : f x ∈ Ioo (-1 : ℝ) 1) :
    f (collarMap f g κ x) = ψ (κ (g ⟨x, h⟩).2) := by
  rw [collarMap_of_mem f g κ h, hψ, g.apply_symm_apply]

include hψ in
/-- A reparametrisation of the coordinate that is continuous on the open set `S` and fixes the
numbers up to `c` gives a map that is continuous below the upper end. -/
theorem continuousOn_collarMap {κ : ℝ → ℝ} {c : ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hκ : ContinuousOn κ S) (hc : ∀ t ≤ c, κ t = t) :
    ContinuousOn (collarMap f g κ)
      {x | f x < ψ c ∨ ∃ h : f x ∈ Ioo (-1 : ℝ) 1, (g ⟨x, h⟩).2 ∈ S} := by
  have hid : ∀ x, f x < ψ c → collarMap f g κ x = x := fun x hx => by
    by_cases h : f x ∈ Ioo (-1 : ℝ) 1
    · have ht : (g ⟨x, h⟩).2 ≤ c := (ψ.lt_iff_lt.1 (show ψ (g ⟨x, h⟩).2 < ψ c from by
        rw [← Subtype.coe_lt_coe, ← hψ]
        exact hx)).le
      rw [collarMap_of_mem f g κ h, hc _ ht, Prod.mk.eta, g.symm_apply_apply]
    · exact collarMap_of_notMem f g κ h
  have hC : IsOpen {x : X | f x ∈ Ioo (-1 : ℝ) 1} := isOpen_Ioo.preimage f.continuous
  refine fun x hx => ContinuousAt.continuousWithinAt ?_
  rcases hx with hx | ⟨h, hxS⟩
  · exact continuousAt_id.congr
      (Filter.eventually_of_mem ((isOpen_Iio.preimage f.continuous).mem_nhds hx)
        fun y hy => (hid y hy).symm)
  · have hr : collarMap f g κ ∘ Subtype.val =
        fun z : {x : X // f x ∈ Ioo (-1 : ℝ) 1} => (g.symm ((g z).1, κ (g z).2) : X) :=
      funext fun z => collarMap_of_mem f g κ z.2
    refine (hC.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨x, h⟩ : {x : X //
      f x ∈ Ioo (-1 : ℝ) 1}))).1 ?_
    erw [hr]
    exact continuous_subtype_val.continuousAt.comp (g.symm.continuous.continuousAt.comp
      ((continuous_fst.continuousAt.comp g.continuous.continuousAt).prodMk
        (((hκ.continuousAt (hS.mem_nhds hxS)).comp continuous_snd.continuousAt).comp
          g.continuous.continuousAt)))

variable (hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1)

include hf hψ in
/-- The part of the surface below a level is homeomorphic to the part below the upper end. -/
theorem nonempty_homeomorph_sublevel {a : ℝ} (ha : a ∈ Ioc (-1 : ℝ) 1) :
    Nonempty ({x // f x < a} ≃ₜ {x // f x < 1}) := by
  rcases ha.2.eq_or_lt with rfl | ha1
  · exact ⟨Homeomorph.refl _⟩
  set τ := ψ.symm ⟨a, ha.1, ha1⟩ with hτ
  have hψτ : (ψ τ : ℝ) = a := by rw [hτ, ψ.apply_symm_apply]
  have hlt : ∀ {x : X} (h : f x ∈ Ioo (-1 : ℝ) 1), f x < a ↔ (g ⟨x, h⟩).2 < τ := fun h => by
    rw [← hψτ, hψ ⟨_, h⟩, Subtype.coe_lt_coe, ψ.lt_iff_lt]
  have hout : ∀ {x : X}, f x < 1 → f x ∉ Ioo (-1 : ℝ) 1 → f x = -1 := fun {x} h1 h =>
    le_antisymm (not_lt.1 fun hh => h ⟨hh, h1⟩) (hf x).1
  have hfix : ∀ κ : ℝ → ℝ, ∀ {x : X}, f x = -1 → collarMap f g κ x = x := fun κ x hx =>
    collarMap_of_notMem f g κ fun h => by linarith [h.1, hx]
  have hup : ∀ x : {x // f x < a}, f (collarMap f g (stretchUp τ) x) < 1 := fun x => by
    by_cases h : f x.1 ∈ Ioo (-1 : ℝ) 1
    · rw [apply_collarMap hψ _ h]
      exact (ψ _).2.2
    · rw [hfix _ (hout (x.2.trans ha1) h), hout (x.2.trans ha1) h]
      norm_num
  have hdown : ∀ x : {x // f x < 1}, f (collarMap f g (squeezeUp τ) x) < a := fun x => by
    by_cases h : f x.1 ∈ Ioo (-1 : ℝ) 1
    · rw [apply_collarMap hψ _ h, ← hψτ, Subtype.coe_lt_coe, ψ.lt_iff_lt]
      exact squeezeUp_lt _ _
    · rw [hfix _ (hout x.2 h), hout x.2 h]
      exact ha.1
  refine ⟨{ toFun := fun x => ⟨_, hup x⟩, invFun := fun x => ⟨_, hdown x⟩,
            left_inv := fun x => ?_, right_inv := fun x => ?_,
            continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · refine Subtype.ext ?_
    by_cases h : f x.1 ∈ Ioo (-1 : ℝ) 1
    · change collarMap f g (squeezeUp τ) (collarMap f g (stretchUp τ) x) = x
      rw [collarMap_of_mem f g (stretchUp τ) h, collarMap_of_mem f g (squeezeUp τ)
        (g.symm _).2, Subtype.coe_eta, g.apply_symm_apply]
      dsimp only
      rw [squeezeUp_stretchUp ((hlt h).1 x.2), Prod.mk.eta, g.symm_apply_apply]
    · have := hout (x.2.trans ha1) h
      change collarMap f g (squeezeUp τ) (collarMap f g (stretchUp τ) x) = x
      rw [hfix _ this, hfix _ this]
  · refine Subtype.ext ?_
    by_cases h : f x.1 ∈ Ioo (-1 : ℝ) 1
    · change collarMap f g (stretchUp τ) (collarMap f g (squeezeUp τ) x) = x
      rw [collarMap_of_mem f g (squeezeUp τ) h, collarMap_of_mem f g (stretchUp τ)
        (g.symm _).2, Subtype.coe_eta, g.apply_symm_apply]
      dsimp only
      rw [stretchUp_squeezeUp, Prod.mk.eta, g.symm_apply_apply]
    · have := hout x.2 h
      change collarMap f g (stretchUp τ) (collarMap f g (squeezeUp τ) x) = x
      rw [hfix _ this, hfix _ this]
  · refine Continuous.subtype_mk (((continuousOn_collarMap hψ isOpen_Iio
      (continuousOn_stretchUp τ) (c := τ - 1) fun t ht => if_pos ht).comp_continuous
        continuous_subtype_val fun x => ?_)) _
    by_cases h : f x.1 ∈ Ioo (-1 : ℝ) 1
    · exact Or.inr ⟨h, (hlt h).1 x.2⟩
    · refine Or.inl ?_
      rw [hout (x.2.trans ha1) h]
      exact (ψ _).2.1
  · refine Continuous.subtype_mk (((continuousOn_collarMap hψ isOpen_univ
      (continuous_squeezeUp τ).continuousOn (c := τ - 1) fun t ht => if_pos ht).comp_continuous
        continuous_subtype_val fun x => ?_)) _
    by_cases h : f x.1 ∈ Ioo (-1 : ℝ) 1
    · exact Or.inr ⟨h, mem_univ _⟩
    · refine Or.inl ?_
      rw [hout x.2 h]
      exact (ψ _).2.1

include hf hψ in
/-- The part of the surface above a level is homeomorphic to the part above the lower end. -/
theorem nonempty_homeomorph_superlevel {b : ℝ} (hb : b ∈ Ico (-1 : ℝ) 1) :
    Nonempty ({x // b < f x} ≃ₜ {x // -1 < f x}) := by
  let f' : C(X, ℝ) := ⟨fun x => -f x, f.continuous.neg⟩
  let g' : {x : X // f' x ∈ Ioo (-1 : ℝ) 1} ≃ₜ Y × ℝ :=
    (((Homeomorph.refl X).subtype fun x => by
      simp only [f', ContinuousMap.coe_mk, Homeomorph.refl_apply, id, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]).trans g).trans
        ((Homeomorph.refl Y).prodCongr (Homeomorph.neg ℝ))
  let ψ' : ℝ ≃o Ioo (-1 : ℝ) 1 :=
    { toFun := fun t =>
        ⟨-(ψ (-t) : ℝ), by linarith [(ψ (-t)).2.2], by linarith [(ψ (-t)).2.1]⟩
      invFun := fun t => -ψ.symm ⟨-(t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩
      left_inv := fun t => by simp
      right_inv := fun t => by simp
      map_rel_iff' := fun {p q} => by
        change -(ψ (-p) : ℝ) ≤ -(ψ (-q) : ℝ) ↔ _
        rw [neg_le_neg_iff, Subtype.coe_le_coe, ψ.le_iff_le, neg_le_neg_iff] }
  have hψ' : ∀ x : {x : X // f' x ∈ Ioo (-1 : ℝ) 1}, f' x.1 = ψ' (g' x).2 := fun x => by
    simp [f', g', ψ', ← hψ]
  obtain ⟨e⟩ := nonempty_homeomorph_sublevel hψ' (fun x => ⟨neg_le_neg (hf x).2, by
    change -f x ≤ 1
    linarith [(hf x).1]⟩) (a := -b) ⟨neg_lt_neg hb.2, by linarith [hb.1]⟩
  exact ⟨(((Homeomorph.refl X).subtype fun x => by simp [f']).trans e).trans
    ((Homeomorph.refl X).subtype fun x => by simp [f', neg_lt])⟩

end Sublevel

/-! ### The closure rules on models -/

namespace IsCollarBuilt

variable {s : Bool} {X : Type v} [TopologicalSpace X]

/-- A contractible space is built by collar-gluings. -/
theorem of_contractible [ContractibleSpace X] : IsCollarBuilt.{u} s X :=
  fun _ hP M ⟨e⟩ => hP.contractible M e.contractibleSpace

/-- Being built by collar-gluings depends on the space up to homeomorphism. -/
theorem congr {X' : Type w} [TopologicalSpace X'] (h : IsCollarBuilt.{u} s X) (e : X ≃ₜ X') :
    IsCollarBuilt.{u} s X' :=
  fun P hP M ⟨a⟩ => h P hP M ⟨a.trans e.symm⟩

/-- A space with a finite clopen partition into spaces built by collar-gluings is built by
collar-gluings. -/
theorem of_partition {ι : Type*} [Finite ι] (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) (hU : ⋃ i, U i = univ)
    (h : ∀ i, IsCollarBuilt.{u} s (U i)) : IsCollarBuilt.{u} s X := by
  intro P hP M ⟨e⟩
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  refine hP.partition M n (fun i => ⟨e ⁻¹' U (σ.symm i), (ho _).preimage e.continuous⟩) ?_ ?_
    fun i => h _ P hP _ ⟨e.subtype fun _ => Iff.rfl⟩
  · exact fun i j hij => (hd fun hh => hij (σ.symm.injective hh)).preimage e
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.symm ▸ mem_univ (e x))
    exact mem_iUnion.2 ⟨σ i, by simpa using hi⟩

/-- The preimage of a basic interval of `[-1, 1]` is built by collar-gluings when the two pieces
and the product of the curve with the line are. -/
theorem preimage_isBasic {Y : Type w} [TopologicalSpace Y] (f : C(X, ℝ))
    (hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1)
    (g : {x : X // f x ∈ Ioo (-1 : ℝ) 1} ≃ₜ Y × ℝ) (ψ : ℝ ≃o Ioo (-1 : ℝ) 1)
    (hψ : ∀ x : {x : X // f x ∈ Ioo (-1 : ℝ) 1}, f x.1 = ψ (g x).2)
    (hneg : IsCollarBuilt.{u} s {x // f x < 1})
    (hpos : IsCollarBuilt.{u} s {x // -1 < f x})
    (hmid : IsCollarBuilt.{u} s (Y × ℝ)) {U : Set ℝ}
    (hU : IntervalOp.IsBasic (Icc (-1 : ℝ) 1) U) :
    IsCollarBuilt.{u} s {x : X // f x ∈ U} := by
  obtain ⟨hsub, hne, hoc, ⟨O, hO, hUO⟩, hnc⟩ := hU
  by_cases hl : (-1 : ℝ) ∈ U
  · have hr : (1 : ℝ) ∉ U := fun h1 => hnc (by
      rw [hsub.antisymm (hoc.out hl h1)]
      exact isCompact_Icc)
    have hbd : BddAbove U := bddAbove_Icc.mono hsub
    set a := sSup U with ha
    have hale : a ≤ 1 := csSup_le ⟨_, hl⟩ fun t ht => (hsub ht).2
    have haU : a ∉ U := fun haU => by
      have ha1 : a < 1 := lt_of_le_of_ne hale fun h => hr (h ▸ haU)
      obtain ⟨c, hc, hcO⟩ := exists_Ico_subset_of_mem_nhds' (hO.mem_nhds (hUO ▸ haU).1) ha1
      have : (a + c) / 2 ∈ U := by
        rw [hUO]
        exact ⟨hcO ⟨by linarith [hc.1], by linarith [hc.1]⟩,
          by linarith [(hsub haU).1, hc.1], by linarith [hc.1, hc.2]⟩
      linarith [le_csSup hbd this, hc.1]
    have hal : -1 < a := lt_of_le_of_ne (le_csSup hbd hl) fun h => haU (h ▸ hl)
    have hiff : ∀ x, f x < a ↔ f x ∈ U := fun x => by
      refine ⟨fun hx => ?_, fun hx => lt_of_le_of_ne (le_csSup hbd hx) fun h => haU (h ▸ hx)⟩
      obtain ⟨t, ht, hxt⟩ := exists_lt_of_lt_csSup ⟨_, hl⟩ hx
      exact hoc.out hl ht ⟨(hf x).1, hxt.le⟩
    obtain ⟨e⟩ := nonempty_homeomorph_sublevel hψ hf ⟨hal, hale⟩
    exact hneg.congr (e.symm.trans ((Homeomorph.refl X).subtype hiff))
  by_cases hr : (1 : ℝ) ∈ U
  · have hbd : BddBelow U := bddBelow_Icc.mono hsub
    set b := sInf U with hb
    have hbge : -1 ≤ b := le_csInf ⟨_, hr⟩ fun t ht => (hsub ht).1
    have hbU : b ∉ U := fun hbU => by
      have hb1 : -1 < b := lt_of_le_of_ne hbge fun h => hl (h.symm ▸ hbU)
      obtain ⟨c, hc, hcO⟩ := exists_Ioc_subset_of_mem_nhds' (hO.mem_nhds (hUO ▸ hbU).1) hb1
      have : (b + c) / 2 ∈ U := by
        rw [hUO]
        exact ⟨hcO ⟨by linarith [hc.2], by linarith [hc.2]⟩,
          by linarith [hc.1, hc.2], by linarith [(hsub hbU).2, hc.2]⟩
      linarith [csInf_le hbd this, hc.2]
    have hblt : b < 1 := lt_of_le_of_ne (csInf_le hbd hr) fun h => hbU (h.symm ▸ hr)
    have hiff : ∀ x, b < f x ↔ f x ∈ U := fun x => by
      refine ⟨fun hx => ?_, fun hx => lt_of_le_of_ne (csInf_le hbd hx) fun h => hbU (h.symm ▸ hx)⟩
      obtain ⟨t, ht, hxt⟩ := exists_lt_of_csInf_lt ⟨_, hr⟩ hx
      exact hoc.out ht hr ⟨hxt.le, (hf x).2⟩
    obtain ⟨e⟩ := nonempty_homeomorph_superlevel hψ hf ⟨hbge, hblt⟩
    exact hpos.congr (e.symm.trans ((Homeomorph.refl X).subtype hiff))
  have hio : U ⊆ Ioo (-1 : ℝ) 1 := fun t ht =>
    ⟨lt_of_le_of_ne (hsub ht).1 fun h => hl (h ▸ ht),
      lt_of_le_of_ne (hsub ht).2 fun h => hr (h ▸ ht)⟩
  let V : Set ℝ := {t | (ψ t : ℝ) ∈ U}
  have hVo : IsOpen V := by
    have : V = (fun t => (ψ t : ℝ)) ⁻¹' O := by
      ext t
      simp only [V, hUO, mem_ofPred_eq, mem_preimage, mem_inter_iff]
      exact and_iff_left (Ioo_subset_Icc_self (ψ t).2)
    rw [this]
    exact hO.preimage (continuous_subtype_val.comp ψ.toHomeomorph.continuous)
  obtain ⟨κ⟩ := nonempty_homeomorph_real_of_ordConnected hVo
    ⟨fun p hp q hq t ht => hoc.out hp hq ⟨ψ.monotone ht.1, ψ.monotone ht.2⟩⟩ (by
      obtain ⟨t, ht⟩ := hne
      exact ⟨ψ.symm ⟨t, hio ht⟩, by simpa [V] using ht⟩)
  let e : {x : X // f x ∈ U} ≃ₜ {p : Y × ℝ // p.2 ∈ V} :=
    (Homeomorph.mk
      { toFun := fun x => (⟨⟨x.1, hio x.2⟩, x.2⟩ : {z : {x : X // f x ∈ Ioo (-1 : ℝ) 1} //
          f z.1 ∈ U})
        invFun := fun z => ⟨z.1.1, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      (by fun_prop) (by fun_prop)).trans
    (g.subtype fun z => by simp [V, ← hψ])
  refine fun P hP M ⟨a⟩ => hmid P hP M ⟨a.trans (e.trans (Homeomorph.mk
      { toFun := fun p => (p.1.1, κ ⟨p.1.2, p.2⟩)
        invFun := fun p => ⟨(p.1, (κ.symm p.2).1), (κ.symm p.2).2⟩
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
      (by fun_prop) (by fun_prop)))⟩

/-- A space with two pieces glued along a collar is built by collar-gluings when the pieces and
the product of the curve with the line are. -/
theorem of_gluing {Y : Type w} [TopologicalSpace Y] (f : C(X, ℝ))
    (hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1) (hY : IsManifoldWithCorners 1 Y)
    (g : {x : X // f x ∈ Ioo (-1 : ℝ) 1} ≃ₜ Y × ℝ) (ψ : ℝ ≃o Ioo (-1 : ℝ) 1)
    (hψ : ∀ x : {x : X // f x ∈ Ioo (-1 : ℝ) 1}, f x.1 = ψ (g x).2)
    (hneg : IsCollarBuilt.{u} s {x // f x < 1})
    (hpos : IsCollarBuilt.{u} s {x // -1 < f x})
    (hmid : IsCollarBuilt.{u} s (Y × ℝ)) : IsCollarBuilt.{u} s X := by
  intro P hP M ⟨e⟩
  let fM : C(M, ℝ) := f.comp (e : C(M, X))
  let gM : ↥(fM ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Y × ℝ :=
    (e.subtype (p := fun x => fM x ∈ Ioo (-1 : ℝ) 1) (q := fun x => f x ∈ Ioo (-1 : ℝ) 1)
      fun _ => Iff.rfl).trans g
  have hψM : ∀ x : ↥(fM ⁻¹' Ioo (-1 : ℝ) 1), fM x.1 = ψ (gM x).2 := fun x => hψ ⟨e x.1, x.2⟩
  let t₀ := ψ.symm ⟨0, by norm_num, by norm_num⟩
  have h0 : (ψ t₀ : ℝ) = 0 := by simp [t₀]
  let Z := fM ⁻¹' {(0 : ℝ)}
  have hzC : ∀ z : Z, fM z.1 ∈ Ioo (-1 : ℝ) 1 := fun z => by
    rw [show fM z.1 = 0 from z.2]
    norm_num
  have hyZ : ∀ y : Y, (gM.symm (y, t₀)).1 ∈ Z := fun y => by
    change fM _ = 0
    rw [hψM, gM.apply_symm_apply]
    exact h0
  have ht₀ : ∀ w : ↥(fM ⁻¹' Ioo (-1 : ℝ) 1), fM w.1 = 0 → ((gM w).1, t₀) = gM w := fun w hw => by
    refine Prod.ext rfl (ψ.injective (Subtype.ext ?_))
    rw [h0, ← hψM, hw]
  let k : Z ≃ₜ Y :=
    { toFun := fun z => (gM ⟨z.1, hzC z⟩).1
      invFun := fun y => ⟨(gM.symm (y, t₀)).1, hyZ y⟩
      left_inv := fun z => Subtype.ext (congrArg (fun w : ↥(fM ⁻¹' Ioo (-1 : ℝ) 1) => w.1)
        ((congrArg gM.symm (ht₀ ⟨z.1, hzC z⟩ z.2)).trans (gM.symm_apply_apply _)))
      right_inv := fun y => congrArg Prod.fst (gM.apply_symm_apply (y, t₀))
      continuous_toFun := continuous_fst.comp (gM.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val hzC))
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
        (gM.symm.continuous.comp (continuous_id.prodMk continuous_const))) hyZ }
  have hZ : IsManifoldWithCorners 1 Z := by
    obtain ⟨hT, hPC, hc⟩ := hY
    have := hT
    refine ⟨inferInstance, k.symm.paracompactSpace_iff.1 hPC, fun z => ?_⟩
    obtain ⟨a, b, c, hab, hz⟩ := hc (k z)
    exact ⟨a, b, k.toOpenPartialHomeomorph.trans c, hab, by simp [hz]⟩
  let gZ : ↥(fM ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Z × ℝ := gM.trans (k.symm.prodCongr (Homeomorph.refl ℝ))
  have htriv : M.IsCollarTrivialization fM gZ := ⟨ψ, fun x => hψM x⟩
  have hcg : M.IsCollarGluing fM := by
    refine ⟨fun x => hf (e x), hZ, fun t => ?_⟩
    let E : ↥(fM ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ Ioo (-1 : ℝ) 1 × Z :=
      gZ.trans ((Homeomorph.prodComm _ _).trans (ψ.toHomeomorph.prodCongr (Homeomorph.refl Z)))
    refine ⟨{
      toFun := E
      invFun := E.symm
      source := univ
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => E.symm_apply_apply x
      right_inv' := fun x _ => E.apply_symm_apply x
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := E.continuous.continuousOn
      continuousOn_invFun := E.symm.continuous.continuousOn
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := preimage_univ.symm
      target_eq := (univ_prod_univ).symm
      proj_toFun := fun x _ => Subtype.ext (hψM x).symm }, mem_univ t⟩
  refine hP.gluing M fM hcg Z gZ htriv ?_
  rintro ⟨U, n, I, hI, hId, rfl⟩
  refine hP.partition _ n (fun i => ⟨{x | fM x.1 ∈ I i}, ?_⟩) ?_ ?_ fun i => ?_
  · exact (Surface.isOpen_preimage_of_isDiscLike fM hcg.1 (hI i).isDiscLike).preimage
      continuous_subtype_val
  · exact fun i j hij => Set.disjoint_left.2 fun x hx hy =>
      Set.disjoint_left.1 (hId hij) hx hy
  · exact eq_univ_of_forall fun x => mem_iUnion.2
      ((mem_iUnion.1 (show fM x.1 ∈ ⋃ i, I i from x.2) :))
  have hm : ∀ x : {x : X // f x ∈ I i}, fM (e.symm x.1) ∈ I i := fun x => by
    simpa [fM] using x.2
  have hm' : ∀ x : {x : X // f x ∈ I i}, e.symm x.1 ∈
      M.preimageOpens fM hcg.1 ⟨⋃ i, I i, n, I, hI, hId, rfl⟩ := fun x => mem_iUnion.2 ⟨i, hm x⟩
  refine (?_ : IsCollarBuilt.{u} s {x : X // f x ∈ I i}) P hP _
    ⟨{ toFun := fun x => ⟨e x.1.1, x.2⟩
       invFun := fun x => ⟨⟨e.symm x.1, hm' x⟩, hm x⟩
       left_inv := fun x => Subtype.ext (Subtype.ext (e.symm_apply_apply _))
       right_inv := fun x => Subtype.ext (e.apply_symm_apply _)
       continuous_toFun := Continuous.subtype_mk (e.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)) fun x => x.2
       continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
        (e.symm.continuous.comp continuous_subtype_val) hm') hm }⟩
  exact preimage_isBasic f hf g ψ hψ hneg hpos hmid (hI i)

/-- The variant of `of_gluing` for the two sides of the level `0`. -/
theorem of_gluing_zero {Y : Type w} [TopologicalSpace Y] (f : C(X, ℝ))
    (hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1) (hY : IsManifoldWithCorners 1 Y)
    (g : {x : X // f x ∈ Ioo (-1 : ℝ) 1} ≃ₜ Y × ℝ) (ψ : ℝ ≃o Ioo (-1 : ℝ) 1)
    (hψ : ∀ x : {x : X // f x ∈ Ioo (-1 : ℝ) 1}, f x.1 = ψ (g x).2)
    (hneg : IsCollarBuilt.{u} s {x // f x < 0}) (hpos : IsCollarBuilt.{u} s {x // 0 < f x})
    (hmid : IsCollarBuilt.{u} s (Y × ℝ)) : IsCollarBuilt.{u} s X := by
  obtain ⟨a⟩ := nonempty_homeomorph_sublevel hψ hf (a := 0) (by norm_num)
  obtain ⟨b⟩ := nonempty_homeomorph_superlevel hψ hf (b := 0) (by norm_num)
  exact of_gluing f hf hY g ψ hψ (hneg.congr a) (hpos.congr b) hmid

end IsCollarBuilt

end FactorizationHomology
