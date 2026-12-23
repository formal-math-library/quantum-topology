import Canon.CobordismProgram.Stabilisation.Proofs.LoopClass
import Canon.CobordismProgram.ThomZoom.Proofs.PlaneFamily
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The Thom space of the planes and the families of affine planes

The Thom space of the normal planes over the values admissible at linear planes maps to affine
planes: a vector `v` of length less than one goes to the plane through `v / √(1 - |v|²)`, the rest
to the empty member.  Cutting off the feet of length more than one goes back, and both composites
are joined to the identity by stretching, so the loops of the Thom space are weakly equivalent to
the loops of planes, and by zooming to the loops of all closed submanifolds.

## Main definitions

* `CobordismProgram.Submanifolds.ThomPlanes`: the Thom space.
* `CobordismProgram.Submanifolds.thomLoopsHom`: the map of loop spaces to planes.

## Main results

* `CobordismProgram.Submanifolds.isWeakEquivalence_thomLoopsHom`
-/

open CategoryTheory Set Filter Canon.Bordism
open scoped Topology unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.Submanifolds

/-- The class of continuous maps into a space. -/
def continuousClass (T : Type) [TopologicalSpace T] : FamilyClass T where
  IsMember v := Continuous v
  comp hv φ := hv.comp φ.continuous
  glue C hC hcov hv := (locallyFinite_of_finite C).continuous (iUnion_eq_univ_iff.2 hcov) hC
    fun j ↦ continuousOn_iff_continuous_domRestrict.2 (hv j)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {D : FieldKind E} (L : C(PlaneValue D d, RealGrassmannian d E))

/-- The disc bundle of the normal planes. -/
abbrev NormalDisc : Type :=
  {p : PlaneValue D d × E // (L p.1).1 p.2 = 0 ∧ ‖p.2‖ ≤ 1}

/-- Vectors of length one are glued to the base point. -/
def thomRel (a b : NormalDisc L ⊕ Unit) : Prop :=
  ∃ q, a = .inl q ∧ b = .inr () ∧ ‖q.1.2‖ = 1

/-- The Thom space of the normal planes. -/
def ThomPlanes : Type :=
  Quot (thomRel L)

/-- The topology of Thom spaces of planes. -/
instance : TopologicalSpace (ThomPlanes L) :=
  inferInstanceAs (TopologicalSpace (Quot (thomRel L)))

/-- The base point. -/
def thomBase : ThomPlanes L :=
  Quot.mk _ (.inr ())

/-- The point of a vector of the disc bundle. -/
def thomMk (q : NormalDisc L) : ThomPlanes L :=
  Quot.mk _ (.inl q)

/-- The map from the disc bundle is continuous. -/
theorem continuous_thomMk : Continuous (thomMk L) :=
  continuous_quot_mk.comp continuous_inl

/-- A vector of length one gives the base point. -/
theorem thomMk_eq_base {q : NormalDisc L} (hq : ‖q.1.2‖ = 1) : thomMk L q = thomBase L :=
  Quot.sound ⟨q, rfl, rfl, hq⟩

/-- Before gluing: the value and the vector of a point of length less than one. -/
def discKey : NormalDisc L ⊕ Unit → Option (PlaneValue D d × E) :=
  Sum.elim (fun q ↦ if ‖q.1.2‖ < 1 then some q.1 else none) fun _ ↦ none

/-- The value and the vector of a point of the Thom space off the base point. -/
def thomKey : ThomPlanes L → Option (PlaneValue D d × E) :=
  Quot.lift (discKey L) <| by
    rintro _ _ ⟨q, rfl, rfl, hq⟩
    simp [discKey, hq]

/-- The key of the point of a vector. -/
theorem thomKey_thomMk (q : NormalDisc L) :
    thomKey L (thomMk L q) = if ‖q.1.2‖ < 1 then some q.1 else none := rfl

/-- The key of the base point. -/
theorem thomKey_base : thomKey L (thomBase L) = none := rfl

/-- The length of a point of the Thom space, one at the base point. -/
def thomRadius : ThomPlanes L → ℝ :=
  Quot.lift (Sum.elim (fun q ↦ ‖q.1.2‖) fun _ ↦ 1) <| by
    rintro _ _ ⟨q, rfl, rfl, hq⟩
    exact hq

/-- The length is continuous. -/
theorem continuous_thomRadius : Continuous (thomRadius L) :=
  continuous_quot_lift _ <|
    continuous_sum_dom.2 ⟨(continuous_snd.comp continuous_subtype_val).norm, continuous_const⟩

/-- The key is defined exactly at lengths less than one, and gives that length there. -/
theorem thomKey_spec (x : ThomPlanes L) :
    (thomRadius L x < 1 ↔ (thomKey L x).isSome) ∧ thomRadius L x ≤ 1 ∧
      ∀ a ∈ thomKey L x, (L a.1).1 a.2 = 0 ∧ ‖a.2‖ = thomRadius L x := by
  induction x using Quot.ind with
  | mk z =>
    rcases z with q | u
    · by_cases h : ‖q.1.2‖ < 1
      · simp [thomKey, thomRadius, discKey, h, q.2.1, q.2.2]
      · simp [thomKey, thomRadius, discKey, h, q.2.2]
    · simp [thomKey, thomRadius, discKey]

/-- The points of the Thom space off the base point, with their values and vectors. -/
theorem exists_thomData :
    ∃ a : {x : ThomPlanes L // thomRadius L x < 1} → PlaneValue D d × E,
      Continuous a ∧ ∀ x, thomKey L x.1 = some (a x) := by
  let a : {x : ThomPlanes L // thomRadius L x < 1} → PlaneValue D d × E := fun x ↦
    (thomKey L x.1).get ((thomKey_spec L x.1).1.1 x.2)
  refine ⟨a, ?_, fun x ↦ (Option.some_get _).symm⟩
  have hq := isQuotientMap_quot_mk (r := thomRel L)
  have hopen : IsOpen {x : ThomPlanes L | thomRadius L x < 1} :=
    isOpen_lt (continuous_thomRadius L) continuous_const
  refine (hq.restrictPreimage_isOpen hopen).continuous_iff.2 ?_
  let get' : {z : NormalDisc L ⊕ Unit // thomRadius L (Quot.mk _ z) < 1} → PlaneValue D d × E :=
    fun z ↦ a ⟨Quot.mk _ z.1, z.2⟩
  change Continuous get'
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  obtain ⟨z, hz⟩ := z
  rcases z with q | u
  · have hev : ∀ᶠ z' : {z : NormalDisc L ⊕ Unit // thomRadius L (Quot.mk _ z) < 1} in
        𝓝 ⟨.inl q, hz⟩, ∃ q', z'.1 = .inl q' :=
      (isOpen_range_inl.preimage continuous_subtype_val).eventually_mem ⟨q, rfl⟩ |>.mono
        fun z' ⟨q', hq'⟩ ↦ ⟨q', hq'.symm⟩
    have hc : Continuous fun z' : {z : NormalDisc L ⊕ Unit // thomRadius L (Quot.mk _ z) < 1} ↦
        Sum.elim (fun q' : NormalDisc L ↦ q'.1) (fun _ ↦ q.1) z'.1 :=
      (continuous_sum_dom.2 ⟨continuous_subtype_val, continuous_const⟩).comp continuous_subtype_val
    refine hc.continuousAt.congr (hev.mono ?_)
    rintro ⟨z', hz'⟩ ⟨q', hq'⟩
    obtain rfl : z' = .inl q' := hq'
    have h' : ‖q'.1.2‖ < 1 := hz'
    refine Option.some_injective _ (((Option.some_get _).trans ?_).symm)
    simp [thomKey, discKey, h']
  · exact absurd hz (lt_irrefl 1)

open Classical in
/-- The point of the Thom space of a foot of length at most one; the base point otherwise. -/
def cut : Option (PlaneValue D d × E) → ThomPlanes L
  | some a => if h : (L a.1).1 a.2 = 0 ∧ ‖a.2‖ ≤ 1 then thomMk L ⟨a, h⟩ else thomBase L
  | none => thomBase L

/-- The member of a value and a foot. -/
def toMember : Option (PlaneValue D d × E) → Member D
  | some a => planeMember L a.1 a.2
  | none => emptyMember D

/-- The foot stretched by the parameter. -/
def stretch (t : ℝ) (w : E) : E :=
  (Real.sqrt (1 - t * ‖w‖ ^ 2))⁻¹ • w

/-- Stretching of a value and a foot, lost at infinity. -/
def expandData (t : ℝ) : Option (PlaneValue D d × E) → Option (PlaneValue D d × E)
  | some a => if t * ‖a.2‖ ^ 2 < 1 then some (a.1, stretch t a.2) else none
  | none => none

open Classical in
/-- The value and the foot of an affine plane. -/
def footData (μ : Member D) : Option (PlaneValue D d × E) :=
  if h : ∃ a : PlaneValue D d × E, (L a.1).1 a.2 = 0 ∧ μ = planeMember L a.1 a.2
  then some h.choose else none

/-- The value and the foot of a member made from them. -/
theorem footData_toMember {o : Option (PlaneValue D d × E)}
    (ho : ∀ a ∈ o, (L a.1).1 a.2 = 0) : footData L (toMember L o) = o := by
  rcases o with _ | a
  · refine dif_neg ?_
    rintro ⟨a, ha, h⟩
    have hmem := self_mem_planeMember L a.1 ha
    rw [← h] at hmem
    simp [toMember, carrier_emptyMember] at hmem
  · have hex : ∃ b : PlaneValue D d × E,
        (L b.1).1 b.2 = 0 ∧ toMember L (some a) = planeMember L b.1 b.2 := ⟨a, ho a rfl, rfl⟩
    rw [footData, dif_pos hex]
    obtain ⟨hb, hab⟩ := hex.choose_spec
    set b := hex.choose
    have ha := ho a rfl
    have hmem := self_mem_planeMember L a.1 ha
    change a.2 ∈ carrier (toMember L (some a)) at hmem
    rw [hab] at hmem
    have hy : a.1 = b.1 := by
      have h := congrFun hab a.2
      rw [planeMember_of_mem L hmem] at h
      change planeMember L a.1 a.2 a.2 = _ at h
      rw [planeMember_of_mem L (self_mem_planeMember L a.1 ha)] at h
      exact Subtype.ext (Option.some_injective _ h)
    have hw := (mem_carrier_planeMember L _ _ _).1 hmem
    rw [← hy, ha] at hw
    exact congrArg some (Prod.ext hy.symm (sub_eq_zero.1 hw.symm).symm)

/-- Stretching keeps feet orthogonal. -/
theorem expandData_orth (t : ℝ) {o : Option (PlaneValue D d × E)}
    (ho : ∀ a ∈ o, (L a.1).1 a.2 = 0) : ∀ a ∈ expandData t o, (L a.1).1 a.2 = 0 := by
  rcases o with _ | b
  · simp [expandData]
  · intro a ha
    simp only [expandData] at ha
    split_ifs at ha with h
    · obtain rfl := Option.some_injective _ ha
      simp [stretch, map_smul, ho b rfl]
    · simp at ha

omit [FiniteDimensional ℝ E] in
/-- The length of a stretched foot is large when the denominator is small. -/
theorem lt_norm_stretch {t R : ℝ} {w : E} (h : t * ‖w‖ ^ 2 < 1)
    (hR : R ^ 2 * (1 - t * ‖w‖ ^ 2) < ‖w‖ ^ 2) : R < ‖stretch t w‖ := by
  have hpos : 0 < 1 - t * ‖w‖ ^ 2 := by linarith
  have hs : 0 < Real.sqrt (1 - t * ‖w‖ ^ 2) := Real.sqrt_pos.2 hpos
  rw [stretch, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, ← div_eq_inv_mul, lt_div_iff₀ hs]
  nlinarith [Real.sq_sqrt hpos.le, norm_nonneg w, hs]

omit [FiniteDimensional ℝ E] in
/-- Stretching is continuous away from infinity. -/
theorem continuousOn_stretch :
    ContinuousOn (fun z : ℝ × E ↦ stretch z.1 z.2) {z | z.1 * ‖z.2‖ ^ 2 < 1} :=
  ((by fun_prop : Continuous fun z : ℝ × E ↦ Real.sqrt (1 - z.1 * ‖z.2‖ ^ 2)).continuousOn.inv₀
    fun z (hz : z.1 * ‖z.2‖ ^ 2 < 1) ↦ (Real.sqrt_pos.2 (by linarith)).ne').smul
      continuous_snd.continuousOn

variable {P : Type} [TopologicalSpace P]

/-- Stretched plane data form families when the stretched feet run off to infinity. -/
theorem isMember_expandData (hL : IsPlaneMap D L) (τ : P → ℝ) (hτ : Continuous τ)
    (o : P → Option (PlaneValue D d × E)) {O : Set P} (hO : IsOpen O)
    (a : O → PlaneValue D d × E) (ha : Continuous a) (horth : ∀ s, (L (a s).1).1 (a s).2 = 0)
    (hin : ∀ s : O, o s = some (a s)) (hout : ∀ s ∉ O, o s = none)
    (hesc : ∀ s ∉ O, ∀ R : ℝ, ∀ᶠ s' in 𝓝 s, ∀ h : s' ∈ O, τ s' * ‖(a ⟨s', h⟩).2‖ ^ 2 < 1 →
      R < ‖stretch (τ s') (a ⟨s', h⟩).2‖) :
    (planeClass D d).IsMember fun s ↦ toMember L (expandData (τ s) (o s)) := by
  classical
  let O' : Set P := {s | ∃ h : s ∈ O, τ s * ‖(a ⟨s, h⟩).2‖ ^ 2 < 1}
  have hc : Continuous fun s : O ↦ τ s.1 * ‖(a s).2‖ ^ 2 :=
    (hτ.comp continuous_subtype_val).mul (((continuous_snd.comp ha).norm).pow 2)
  have hO' : IsOpen O' := by
    convert hO.isOpenMap_subtype_val _ (isOpen_lt hc continuous_const) using 1
    ext s
    exact ⟨fun ⟨h, hs⟩ ↦ ⟨⟨s, h⟩, hs, rfl⟩, fun ⟨z, hz, he⟩ ↦ he ▸ ⟨z.2, hz⟩⟩
  let a' : O' → O := fun s ↦ ⟨s.1, s.2.choose⟩
  have ha' : Continuous a' := continuous_subtype_val.subtype_mk _
  have hlt : ∀ s : O', τ s.1 * ‖(a (a' s)).2‖ ^ 2 < 1 := fun s ↦ s.2.choose_spec
  have hw : Continuous fun s : O' ↦ stretch (τ s.1) (a (a' s)).2 :=
    continuousOn_stretch.comp_continuous
      ((hτ.comp continuous_subtype_val).prodMk (continuous_snd.comp (ha.comp ha'))) hlt
  have heq : (fun s ↦ toMember L (expandData (τ s) (o s))) =
      planeData L O' (fun s ↦ (a (a' s)).1) fun s ↦ stretch (τ s.1) (a (a' s)).2 := by
    funext s
    by_cases h : s ∈ O'
    · obtain ⟨hs, hlt'⟩ := h
      simp [planeData, show s ∈ O' from ⟨hs, hlt'⟩, hin ⟨s, hs⟩, expandData, hlt', toMember, a']
    · simp only [planeData, h, dite_false]
      by_cases hs : s ∈ O
      · have hn : ¬ τ s * ‖(a ⟨s, hs⟩).2‖ ^ 2 < 1 := fun h' ↦ h ⟨hs, h'⟩
        simp [hin ⟨s, hs⟩, expandData, hn, toMember]
      · simp [hout s hs, expandData, toMember]
  rw [heq]
  refine planeClass_isMember_planeData hL hO' (continuous_fst.comp (ha.comp ha')) hw
    (fun s ↦ by simp [stretch, map_smul, horth]) fun s hs R ↦ ?_
  by_cases h : s ∈ O
  · have hge : 1 ≤ τ s * ‖(a ⟨s, h⟩).2‖ ^ 2 := not_lt.1 fun h' ↦ hs ⟨h, h'⟩
    have hwpos : 0 < ‖(a ⟨s, h⟩).2‖ ^ 2 := by
      by_contra h0
      have := le_antisymm (not_lt.1 h0) (sq_nonneg _)
      rw [this] at hge
      norm_num at hge
    have hev : ∀ᶠ z : O in 𝓝 ⟨s, h⟩,
        R ^ 2 * (1 - τ z.1 * ‖(a z).2‖ ^ 2) < ‖(a z).2‖ ^ 2 :=
      (((continuous_const.mul (continuous_const.sub hc)).continuousAt).eventually_lt
        (((continuous_snd.comp ha).norm.pow 2).continuousAt)
        (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) (sub_nonpos.2 hge)) hwpos))
    rw [nhds_subtype_eq_comap, eventually_comap] at hev
    filter_upwards [hev] with s' hs' hh
    exact lt_norm_stretch (hlt ⟨s', hh⟩) (hs' (a' ⟨s', hh⟩) rfl)
  · filter_upwards [hesc s h R] with s' hs' hh
    exact hs' (a' ⟨s', hh⟩).2 (hlt ⟨s', hh⟩)

/-- The affine plane of a point of the Thom space. -/
def blowUp (x : ThomPlanes L) : Member D :=
  toMember L (expandData 1 (thomKey L x))

/-- The point of the Thom space of an affine plane. -/
def squeeze (μ : Member D) : ThomPlanes L :=
  cut L (footData L μ)

/-- The points of the Thom space along the stretching. -/
def thomHomotopy (x : ThomPlanes L) (t : I) : ThomPlanes L :=
  cut L (expandData (t : ℝ) (thomKey L x))

/-- The members along the stretching. -/
def memberHomotopy (μ : Member D) (t : I) : Member D :=
  toMember L (expandData (t : ℝ) (footData L μ))

variable {L}

/-- Continuous maps to the Thom space give families of planes. -/
theorem isMember_blowUp (hL : IsPlaneMap D L) {f : P → ThomPlanes L} (hf : Continuous f) :
    (planeClass D d).IsMember (blowUp L ∘ f) := by
  obtain ⟨a, ha, hkey⟩ := exists_thomData L
  let O : Set P := {s | thomRadius L (f s) < 1}
  let g : O → {x : ThomPlanes L // thomRadius L x < 1} := fun s ↦ ⟨f s.1, s.2⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hr : Continuous fun s ↦ thomRadius L (f s) := (continuous_thomRadius L).comp hf
  refine isMember_expandData L hL (fun _ ↦ 1) continuous_const (fun s ↦ thomKey L (f s))
    (isOpen_lt hr continuous_const) (fun s ↦ a (g s)) (ha.comp hg)
    (fun s ↦ ((thomKey_spec L _).2.2 _ (hkey (g s))).1) (fun s ↦ hkey (g s))
    (fun s hs ↦ Option.not_isSome_iff_eq_none.1 fun h ↦ hs ((thomKey_spec L _).1.2 h))
    fun s hs R ↦ ?_
  have hs1 : thomRadius L (f s) = 1 := le_antisymm (thomKey_spec L _).2.1 (not_lt.1 hs)
  have hev : ∀ᶠ s' in 𝓝 s,
      R ^ 2 * (1 - thomRadius L (f s') ^ 2) < thomRadius L (f s') ^ 2 :=
    ((continuous_const.mul (continuous_const.sub (hr.pow 2))).continuousAt).eventually_lt
      (hr.pow 2).continuousAt (by simp [hs1])
  filter_upwards [hev] with s' hs' hh hlt
  refine lt_norm_stretch hlt ?_
  rw [one_mul, show ‖(a (g ⟨s', hh⟩)).2‖ = thomRadius L (f s') from
    ((thomKey_spec L _).2.2 _ (hkey (g ⟨s', hh⟩))).2]
  exact hs'

/-- The values and feet of the members of a family of planes. -/
theorem exists_footData (hL : IsPlaneMap D L) {v : P → Member D}
    (hv : (planeClass D d).IsMember v) :
    ∃ (O : Set P) (a : O → PlaneValue D d × E), IsOpen O ∧ Continuous a ∧
      (∀ s, (L (a s).1).1 (a s).2 = 0) ∧ (∀ s : O, footData L (v s) = some (a s)) ∧
      (∀ s ∉ O, footData L (v s) = none) ∧
      (∀ s ∉ O, ∀ R : ℝ, ∀ᶠ s' in 𝓝 s, ∀ h : s' ∈ O, R < ‖(a ⟨s', h⟩).2‖) ∧
      ∀ s, toMember L (footData L (v s)) = v s := by
  classical
  obtain ⟨O, y, w, hO, hy, hw, horth, hesc, heq⟩ := exists_planeData hL hv
  have hin : ∀ s : O, footData L (v s) = some (y s, w s) := fun s ↦ by
    rw [heq, show planeData L O y w s.1 = toMember L (some (y s, w s)) by
      simp [planeData, s.2, toMember]]
    exact footData_toMember L fun a ha ↦ by obtain rfl := Option.some_injective _ ha; exact horth s
  have hout : ∀ s ∉ O, footData L (v s) = none := fun s hs ↦ by
    rw [heq, show planeData L O y w s = toMember L none by simp [planeData, hs, toMember]]
    exact footData_toMember L (by simp)
  refine ⟨O, fun s ↦ (y s, w s), hO, hy.prodMk hw, horth, hin, hout, hesc, fun s ↦ ?_⟩
  by_cases hs : s ∈ O
  · rw [show footData L (v s) = _ from hin ⟨s, hs⟩, heq]
    simp [planeData, hs, toMember]
  · rw [hout s hs, heq]
    simp [planeData, hs, toMember]

/-- Families of planes give continuous maps to the Thom space. -/
theorem continuous_squeeze (hL : IsPlaneMap D L) {v : P → Member D}
    (hv : (planeClass D d).IsMember v) : Continuous (squeeze L ∘ v) := by
  classical
  obtain ⟨O, a, hO, ha, horth, hin, hout, hesc, -⟩ := exists_footData hL hv
  let A : Set P := {s | ∃ h : s ∈ O, ‖(a ⟨s, h⟩).2‖ ≤ 1}
  let B : Set P := {s | ∃ h : s ∈ O, ‖(a ⟨s, h⟩).2‖ < 1}ᶜ
  have hn : Continuous fun s : O ↦ ‖(a s).2‖ := (continuous_snd.comp ha).norm
  have hA : IsClosed A := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs ↦ ?_)
    by_cases h : s ∈ O
    · refine mem_of_superset ((hO.isOpenMap_subtype_val _ (isOpen_lt continuous_const hn)).mem_nhds
        ⟨⟨s, h⟩, not_le.1 fun hle ↦ hs ⟨h, hle⟩, rfl⟩) ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨h', hle⟩
      exact absurd hle (not_le.2 hz)
    · filter_upwards [hesc s h 1] with s' hs'
      rintro ⟨h', hle⟩
      exact absurd hle (not_le.2 (hs' h'))
  have hB : IsClosed B := by
    refine IsOpen.isClosed_compl ?_
    convert hO.isOpenMap_subtype_val _ (isOpen_lt hn continuous_const) using 1
    ext s
    exact ⟨fun ⟨h, hs⟩ ↦ ⟨⟨s, h⟩, hs, rfl⟩, fun ⟨z, hz, he⟩ ↦ he ▸ ⟨z.2, hz⟩⟩
  have hAB : A ∪ B = univ := eq_univ_of_forall fun s ↦
    (em (∃ h : s ∈ O, ‖(a ⟨s, h⟩).2‖ < 1)).imp (fun ⟨h, hs⟩ ↦ ⟨h, hs.le⟩) id
  rw [← continuousOn_univ, ← hAB]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · rw [continuousOn_iff_continuous_domRestrict]
    let q : A → NormalDisc L := fun s ↦
      ⟨a ⟨s.1, s.2.choose⟩, horth _, s.2.choose_spec⟩
    refine ((continuous_thomMk L).comp (f := q)
      ((ha.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)).congr fun s ↦ ?_
    show thomMk L (q s) = cut L (footData L (v s.1))
    rw [show footData L (v s.1) = _ from hin ⟨s.1, s.2.choose⟩]
    simp only [cut]
    rw [dif_pos ⟨horth _, s.2.choose_spec⟩]
  · refine (continuousOn_const (c := thomBase L)).congr fun s hs ↦ ?_
    show cut L (footData L (v s)) = thomBase L
    by_cases h : s ∈ O
    · rw [show footData L (v s) = _ from hin ⟨s, h⟩]
      simp only [cut]
      split_ifs with h'
      · exact thomMk_eq_base L (le_antisymm h'.2 (not_lt.1 fun hlt ↦ hs ⟨h, hlt⟩))
      · rfl
    · rw [hout s h]
      rfl

/-- The stretching of the Thom space is continuous. -/
theorem continuous_thomHomotopy :
    Continuous fun z : ThomPlanes L × I ↦ thomHomotopy L z.1 z.2 := by
  classical
  refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
  have hinl : Continuous fun z : NormalDisc L × I ↦ thomHomotopy L (thomMk L z.1) z.2 := by
    let n : NormalDisc L × I → ℝ := fun z ↦ (1 + (z.2 : ℝ)) * ‖z.1.1.2‖ ^ 2
    have hn : Continuous n := by fun_prop
    have hlt : ∀ z : {z // n z ≤ 1}, (z.1.2 : ℝ) * ‖z.1.1.1.2‖ ^ 2 < 1 := fun z ↦ by
      have h : (1 + (z.1.2 : ℝ)) * ‖z.1.1.1.2‖ ^ 2 ≤ 1 := z.2
      by_contra hc
      have h0 : ‖z.1.1.1.2‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      rw [h0, mul_zero] at hc
      exact hc one_pos
    have hnorm : ∀ z : NormalDisc L × I, (z.2 : ℝ) * ‖z.1.1.2‖ ^ 2 < 1 →
        (‖stretch (z.2 : ℝ) z.1.1.2‖ ≤ 1 ↔ n z ≤ 1) := fun z h ↦ by
      have hs := Real.sqrt_pos.2 (sub_pos.2 h)
      rw [stretch, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, ← div_eq_inv_mul, div_le_one hs,
        Real.le_sqrt (norm_nonneg _) (by linarith)]
      constructor <;> intro h' <;> simp only [n] at * <;> nlinarith
    let q : {z // n z ≤ 1} → NormalDisc L := fun z ↦
      ⟨(z.1.1.1.1, stretch (z.1.2 : ℝ) z.1.1.1.2), by simp [stretch, map_smul, z.1.1.2.1],
        (hnorm z.1 (hlt z)).2 z.2⟩
    have hq : Continuous q := ((continuous_fst.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuousOn_stretch.comp_continuous ((continuous_subtype_val.comp (continuous_snd.comp
          continuous_subtype_val)).prodMk (continuous_snd.comp (continuous_subtype_val.comp
            (continuous_fst.comp continuous_subtype_val)))) hlt)).subtype_mk _
    rw [← continuousOn_univ, show (univ : Set (NormalDisc L × I)) = {z | n z ≤ 1} ∪ {z | 1 ≤ n z}
      from (eq_univ_of_forall fun z ↦ (le_total (n z) 1)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hn continuous_const)
      (isClosed_le continuous_const hn)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine ((continuous_thomMk L).comp hq).congr fun z ↦ ?_
      show thomMk L (q z) = thomHomotopy L (thomMk L z.1.1) z.1.2
      by_cases h1 : ‖z.1.1.1.2‖ < 1
      · simp only [thomHomotopy, thomKey_thomMk, h1, if_true, expandData,
          hlt z, cut]
        rw [dif_pos (q z).2]
      · have h2 : ‖z.1.1.1.2‖ = 1 := le_antisymm z.1.1.2.2 (not_lt.1 h1)
        have hz : n z.1 ≤ 1 := z.2
        have ht : (z.1.2 : ℝ) = 0 := le_antisymm (by simp only [n, h2] at hz; linarith) z.1.2.2.1
        simp only [thomHomotopy, thomKey_thomMk, h1, if_false, expandData,
          cut]
        exact thomMk_eq_base L (by simp [q, stretch, ht, h2])
    · refine (continuousOn_const (c := thomBase L)).congr fun z hz ↦ ?_
      by_cases h1 : ‖z.1.1.2‖ < 1
      · simp only [thomHomotopy, thomKey_thomMk, h1, if_true, expandData]
        split_ifs with h3
        · simp only [cut]
          split_ifs with h4
          · have hn1 : n z = 1 := le_antisymm ((hnorm z h3).1 h4.2) hz
            refine thomMk_eq_base L ?_
            have hs := Real.sqrt_pos.2 (sub_pos.2 h3)
            show ‖stretch (z.2 : ℝ) z.1.1.2‖ = 1
            rw [stretch, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, ← div_eq_inv_mul,
              div_eq_one_iff_eq hs.ne', eq_comm, Real.sqrt_eq_iff_eq_sq
                (by linarith) (norm_nonneg _)]
            simp only [n] at hn1
            linarith
          · rfl
        · rfl
      · simp only [thomHomotopy, thomKey_thomMk, h1, if_false, expandData,
          cut]
  have hc : Continuous fun x : (NormalDisc L × I) ⊕ (Unit × I) ↦
      Sum.elim (fun z : NormalDisc L × I ↦ thomHomotopy L (thomMk L z.1) z.2)
        (fun _ ↦ thomBase L) x :=
    continuous_sum_dom.2 ⟨hinl, continuous_const⟩
  refine (hc.comp (Homeomorph.sumProdDistrib).continuous).congr ?_
  rintro ⟨a | a, t⟩ <;> rfl

/-- Families of planes give families along the stretching. -/
theorem isMember_memberHomotopy (hL : IsPlaneMap D L) {v : P → Member D}
    (hv : (planeClass D d).IsMember v) :
    (planeClass D d).IsMember fun z : P × I ↦ memberHomotopy L (v z.1) z.2 := by
  obtain ⟨O, a, hO, ha, horth, hin, hout, hesc, -⟩ := exists_footData hL hv
  refine isMember_expandData L hL (fun z : P × I ↦ (z.2 : ℝ)) (by fun_prop)
    (fun z ↦ footData L (v z.1)) (hO.preimage continuous_fst)
    (fun z ↦ a ⟨z.1.1, z.2⟩)
    (ha.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
    (fun z ↦ horth _) (fun z ↦ hin ⟨z.1.1, z.2⟩) (fun z hz ↦ hout z.1 hz) fun z hz R ↦ ?_
  filter_upwards [(continuous_fst.tendsto z).eventually (hesc z.1 hz R)] with z' hz' hh hlt
  refine lt_of_lt_of_le (hz' hh) ?_
  have hs := Real.sqrt_pos.2 (sub_pos.2 hlt)
  rw [stretch, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
  refine le_mul_of_one_le_left (norm_nonneg _) (one_le_inv_iff₀.2 ⟨hs, ?_⟩)
  refine Real.sqrt_le_one.2 ?_
  nlinarith [z'.2.2.1, sq_nonneg ‖(a ⟨z'.1, hh⟩).2‖]

/-- The beginning of the stretching of the Thom space is the identity. -/
theorem thomHomotopy_zero (x : ThomPlanes L) : thomHomotopy L x 0 = x := by
  induction x using Quot.ind with
  | mk z =>
    rcases z with q | u
    · change thomHomotopy L (thomMk L q) 0 = thomMk L q
      by_cases h : ‖q.1.2‖ < 1
      · simp [thomHomotopy, thomKey_thomMk, h, expandData, stretch, cut, q.2]
      · simp only [thomHomotopy, thomKey_thomMk, h, if_false, expandData, cut]
        exact (thomMk_eq_base L (le_antisymm q.2.2 (not_lt.1 h))).symm
    · rfl

/-- The end of the stretching of the Thom space is blowing up and squeezing. -/
theorem thomHomotopy_one (x : ThomPlanes L) : thomHomotopy L x 1 = squeeze L (blowUp L x) := by
  rw [squeeze, blowUp, footData_toMember L (expandData_orth L 1 fun a ha ↦
    ((thomKey_spec L x).2.2 a ha).1)]
  rfl

/-- The end of the stretching of members is squeezing and blowing up. -/
theorem memberHomotopy_one (μ : Member D) (ho : ∀ a ∈ footData L μ, (L a.1).1 a.2 = 0) :
    memberHomotopy L μ 1 = blowUp L (squeeze L μ) := by
  show toMember L (expandData 1 (footData L μ)) = toMember L (expandData 1 (thomKey L (cut L _)))
  rcases hμ : footData L μ with _ | a
  · rfl
  · have ha := ho a hμ
    by_cases h : ‖a.2‖ < 1
    · simp [cut, ha, h.le, thomKey_thomMk, h]
    · by_cases h' : ‖a.2‖ ≤ 1
      · simp [cut, ha, h', thomKey_thomMk, h, expandData]
      · simp [cut, h', h, thomKey_base, expandData]

variable (L)

/-- The base point gives the empty member. -/
theorem blowUp_base : blowUp L (thomBase L) = emptyMember D := rfl

/-- The empty member gives the base point. -/
theorem squeeze_empty : squeeze L (emptyMember D) = thomBase L := by
  rw [squeeze, show emptyMember D = toMember L none from rfl, footData_toMember L (by simp)]
  rfl

/-- The loops of the Thom space as loops of planes. -/
def thomLoopsHom (hL : IsPlaneMap D L) (q : ℕ) :
    ((continuousClass (ThomPlanes L)).loops q (thomBase L)).space ⟶
      ((planeClass D d).loops q (emptyMember D)).space :=
  FamilyClass.loopsHom (F := continuousClass (ThomPlanes L)) (G := planeClass D d) q (blowUp L)
    (blowUp_base L) fun _ hv ↦ isMember_blowUp hL hv

/-- The loops of planes as loops of the Thom space. -/
def squeezeLoopsHom (hL : IsPlaneMap D L) (q : ℕ) :
    ((planeClass D d).loops q (emptyMember D)).space ⟶
      ((continuousClass (ThomPlanes L)).loops q (thomBase L)).space :=
  FamilyClass.loopsHom (F := planeClass D d) (G := continuousClass (ThomPlanes L)) q (squeeze L)
    (squeeze_empty L) fun _ hv ↦ continuous_squeeze hL hv

/-- **The Thom space of the normal planes.** Its loops are weakly equivalent to the loops of
affine planes with constant values and empty members. -/
theorem isWeakEquivalence_thomLoopsHom (hL : IsPlaneMap D L) (q : ℕ) :
    HigherCat.IsWeakEquivalence (thomLoopsHom L hL q) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (squeezeLoopsHom L hL q) ?_ ?_
  · refine (FamilyClass.mk_pushHom_eq_of_homotopy
      (F := (continuousClass (ThomPlanes L)).loops q (thomBase L))
      (G := (continuousClass (ThomPlanes L)).loops q (thomBase L))
      (f := fun γ ↦ squeeze L ∘ blowUp L ∘ γ) (g := id) ?_ (fun _ hv ↦ hv)
      (fun γ t u ↦ thomHomotopy L (γ u) (σ t)) ?_ ?_ ?_)
    · exact fun v hv ↦ ⟨continuous_squeeze hL (isMember_blowUp hL hv.1), fun x u hu ↦ by
        show squeeze L (blowUp L (v x u)) = thomBase L
        rw [hv.2 x u hu, blowUp_base, squeeze_empty]⟩
    · refine fun {P} _ v hv ↦ ⟨?_, fun x u hu ↦ ?_⟩
      · exact (continuous_thomHomotopy (L := L)).comp (f := fun p : (P × I) × (Fin q → I) ↦
          ((v p.1.1 p.2, σ p.1.2) : ThomPlanes L × I)) ((hv.1.comp (f := fun p :
            (P × I) × (Fin q → I) ↦ ((p.1.1, p.2) : P × (Fin q → I))) (by fun_prop)).prodMk
              (unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)))
      · show thomHomotopy L (v x.1 u) (σ x.2) = thomBase L
        rw [hv.2 x.1 u hu]
        rfl
    · intro P _ v hv x
      funext u
      show thomHomotopy L (v x u) (σ 0) = _
      rw [unitInterval.symm_zero, thomHomotopy_one]
      rfl
    · intro P _ v hv x
      funext u
      show thomHomotopy L (v x u) (σ 1) = _
      rw [unitInterval.symm_one, thomHomotopy_zero]
      rfl
  · refine (FamilyClass.mk_pushHom_eq_of_homotopy
      (F := (planeClass D d).loops q (emptyMember D))
      (G := (planeClass D d).loops q (emptyMember D))
      (f := fun γ ↦ blowUp L ∘ squeeze L ∘ γ) (g := id) ?_ (fun _ hv ↦ hv)
      (fun γ t u ↦ memberHomotopy L (γ u) (σ t)) ?_ ?_ ?_)
    · exact fun v hv ↦ ⟨isMember_blowUp hL (continuous_squeeze hL hv.1), fun x u hu ↦ by
        show blowUp L (squeeze L (v x u)) = emptyMember D
        rw [hv.2 x u hu, squeeze_empty, blowUp_base]⟩
    · refine fun {P} _ v hv ↦ ⟨?_, fun x u hu ↦ ?_⟩
      · exact (planeClass D d).comp (isMember_memberHomotopy hL hv.1)
          ⟨fun p : (P × I) × (Fin q → I) ↦ ((p.1.1, p.2), σ p.1.2), by fun_prop⟩
      · show memberHomotopy L (v x.1 u) (σ x.2) = emptyMember D
        rw [hv.2 x.1 u hu, memberHomotopy, show emptyMember D = toMember L none from rfl,
          footData_toMember L (by simp)]
        rfl
    · intro P _ v hv x
      funext u
      show memberHomotopy L (v x u) (σ 0) = _
      obtain ⟨O, a, -, -, horth, hin, hout, -, -⟩ := exists_footData hL hv.1
      rw [unitInterval.symm_zero, memberHomotopy_one]
      · rfl
      intro b hb
      by_cases h : (x, u) ∈ O
      · obtain rfl := Option.some_injective _ ((hin ⟨_, h⟩).symm.trans hb)
        exact horth _
      · have h0 := (hout (x, u) h).symm.trans hb
        simp at h0
    · intro P _ v hv x
      funext u
      show memberHomotopy L (v x u) (σ 1) = _
      obtain ⟨O, a, -, -, -, -, -, -, heq⟩ := exists_footData hL hv.1
      rw [unitInterval.symm_one, memberHomotopy]
      have h0 : ∀ o : Option (PlaneValue D d × E), expandData ((0 : I) : ℝ) o = o := fun o ↦ by
        rcases o with _ | b <;> simp [expandData, stretch]
      rw [h0]
      exact heq (x, u)

end CobordismProgram.Submanifolds
