/-
Germs at the lines, and cobordisms in which space off the lines is replaced by them.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Stack
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalDegree
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Window
import Canon.Lemmas.FiniteTypeFoundations.Topology.SmoothPiece
import Canon.Lemmas.FiniteTypeFoundations.Topology.TubeFirstHomology

/-!
# Germs at the lines and their fillings

A germ for a tangle is a map near the vertical lines and far away which carries the lines onto
the strands.  When a cobordism contains space off the lines, cutting out what lies off the domain
of the germ and gluing space off the strands gives another cobordism, a filling.  A germ puts no
twist on a line when the loops near the lines that die off them still die off the strands.

## Main definitions and results

* `FiniteTypeFoundations.Slots.IsLineGerm`, `IsLineEmbedding`, `IsFillingVia`, `IsFilling`.
* `FiniteTypeFoundations.Slots.DiesUnder`, `Preserves`, `IsUntwisted`.
* `FiniteTypeFoundations.Slots.IsFillingVia.self`: the filling by the identity.
-/

open Set Topology TopManifold AlgebraicTopology SingularHomology FiniteTypeFoundations.LocalDegree
open Canon (SlabTangle)
open Canon.SlabTangle (straight)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {g f m : ℕ}

/-- The lines are those of the straight tangle. -/
theorem lineTubes_zero_eq_iUnion (m : ℕ) :
    lineTubes m 0 = ⋃ i, range ((straight m 0).toFun i) := by
  ext x
  simp only [lineTubes, mem_ofPred_eq, norm_le_zero_iff, mem_iUnion, mem_range,
    Canon.SlabTangle.straight_toFun]
  refine exists_congr fun i => ⟨fun h => ⟨x 2, ?_⟩, ?_⟩
  · have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp [lineCoord] at h0 h1
    ext l
    fin_cases l <;> simp <;> linarith
  · rintro ⟨t, rfl⟩
    simp [lineCoord, Complex.ext_iff]

/-- The strands of a tangle, extended vertically, form a closed set. -/
theorem isClosed_range_toFun (γ : SlabTangle m 0) (i : Fin m) :
    IsClosed (range (γ.toFun i)) := by
  have hs : ∀ t, t ∉ Icc (0 : ℝ) 1 → γ.toFun i t = (straight m 0).toFun i t := fun t ht =>
    γ.toFun_of_notMem_Ioo i fun h => ht (Ioo_subset_Icc_self h)
  have e : range (γ.toFun i) =
      γ.toFun i '' Icc 0 1 ∪ (straight m 0).toFun i '' (Iic 0 ∪ Ici 1) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · exact .inl ⟨t, ht, rfl⟩
      · refine .inr ⟨t, ?_, (hs t ht).symm⟩
        rcases not_and_or.1 ht with h | h
        · exact .inl (not_le.1 h).le
        · exact .inr (not_le.1 h).le
    · rintro (⟨t, -, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨t, rfl⟩
      · refine ⟨t, γ.toFun_of_notMem_Ioo i fun h => ?_⟩
        rcases ht with ht | ht
        · exact absurd h.1 (not_lt.2 ht)
        · exact absurd h.2 (not_lt.2 ht)
  have hcl : IsClosedEmbedding ((straight m 0).toFun i) := by
    refine Function.LeftInverse.isClosedEmbedding (f := fun x : Space => x 2) (fun t => by simp)
      (PiLp.continuous_apply 2 _ (2 : Fin 3)) ((straight m 0).smooth i).continuous
  rw [e]
  exact ((isCompact_Icc.image (γ.smooth i).continuous).isClosed).union
    (hcl.isClosedMap _ (isClosed_Iic.union isClosed_Ici))

/-- `h` is defined near the lines and far away, is the identity far away, and carries each line
onto the whole strand of the tangle `γ`. -/
structure IsLineGerm (γ : SlabTangle m 0) (h : Space → Space) (U : Set Space) : Prop where
  isOpen : IsOpen U
  lines_subset : lineTubes m 0 ⊆ U
  contDiffOn : ContDiffOn ℝ ∞ h U
  det_pos : ∀ x ∈ U, 0 < (fderiv ℝ h x).det
  injOn : InjOn h U
  eventually_id : ∃ C, IsCompact C ∧ Cᶜ ⊆ U ∧ ∀ x ∉ C, h x = x
  image_line : ∀ i, h '' range ((straight m 0).toFun i) = range (γ.toFun i)

namespace IsLineGerm

variable {γ : SlabTangle m 0} {h : Space → Space} {U U' : Set Space}

/-- What lies off the domain of a germ is compact. -/
theorem isCompact_compl (hh : IsLineGerm γ h U) : IsCompact Uᶜ := by
  obtain ⟨C, hC, hCU, -⟩ := hh.eventually_id
  exact hC.of_isClosed_subset hh.isOpen.isClosed_compl (compl_subset_comm.1 hCU)

/-- A germ carries the lines onto the strands. -/
theorem image_lineTubes (hh : IsLineGerm γ h U) :
    h '' lineTubes m 0 = ⋃ i, range (γ.toFun i) := by
  simp only [lineTubes_zero_eq_iUnion, image_iUnion, hh.image_line]

/-- The image of the lines is closed. -/
theorem isClosed_image (hh : IsLineGerm γ h U) : IsClosed (h '' lineTubes m 0) :=
  hh.image_lineTubes ▸ isClosed_iUnion_of_finite fun i => isClosed_range_toFun γ i

/-- Off the lines a germ keeps off their image. -/
theorem apply_notMem (hh : IsLineGerm γ h U) {x : Space} (hx : x ∈ U \ lineTubes m 0) :
    h x ∉ h '' lineTubes m 0 := fun ⟨_, hy, e⟩ =>
  hx.2 (hh.injOn (hh.lines_subset hy) hx.1 e ▸ hy)

/-- A germ keeps the classes of space. -/
theorem carries (hh : IsLineGerm γ h U) {x : Space} (hx : x ∈ U) :
    Carries spaceClass spaceClass h x :=
  (carries_spaceClass_of_hasFDerivAt hh.isOpen hx hh.contDiffOn.continuousOn hh.injOn
    ((hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt).1 (hh.det_pos x hx)

/-- A germ on a smaller domain is a germ. -/
theorem mono (hh : IsLineGerm γ h U) (hU : U' ⊆ U) (ho : IsOpen U')
    (hl : lineTubes m 0 ⊆ U') (hc : IsCompact U'ᶜ) : IsLineGerm γ h U' where
  isOpen := ho
  lines_subset := hl
  contDiffOn := hh.contDiffOn.mono hU
  det_pos x hx := hh.det_pos x (hU hx)
  injOn := hh.injOn.mono hU
  eventually_id := by
    obtain ⟨C, hC, -, hid⟩ := hh.eventually_id
    exact ⟨C ∪ U'ᶜ, hC.union hc, fun x hx => not_not.1 fun hn => hx (.inr hn),
      fun x hx => hid x fun hm => hx (.inl hm)⟩
  image_line := hh.image_line

/-- The identity is a germ for the straight tangle. -/
theorem id_straight (ho : IsOpen U) (hl : lineTubes m 0 ⊆ U) (hc : IsCompact Uᶜ) :
    IsLineGerm (straight m 0) id U where
  isOpen := ho
  lines_subset := hl
  contDiffOn := contDiffOn_id
  det_pos x _ := by simp [fderiv_id, ContinuousLinearMap.det]
  injOn := injOn_id _
  eventually_id := ⟨Uᶜ, hc, (compl_compl U).subset, fun _ _ => rfl⟩
  image_line i := image_id _

/-- Beside a closed set which meets placed space only outside it, the placed image of the lines
is closed whenever the placed lines are. -/
theorem isClosed_union_image (hh : IsLineGerm γ h U) {j : Space → Space} {A : Set Space}
    (hj : IsOpenEmbedding j) (hA : Disjoint A (range j))
    (hc : IsClosed (A ∪ j '' lineTubes m 0)) :
    IsClosed (A ∪ j '' (h '' lineTubes m 0)) := by
  obtain ⟨C, hC, hCU, hid⟩ := hh.eventually_id
  obtain ⟨r, hr⟩ := hC.isBounded.subset_ball 0
  set B := Metric.ball (0 : Space) r
  set K := lineTubes m 0 ∩ Metric.closedBall (0 : Space) r
  have hK : IsCompact (h '' K) := ((isCompact_closedBall _ _).inter_left
    (isClosed_lineTubes 0)).image_of_continuousOn
      (hh.contDiffOn.continuousOn.mono (inter_subset_left.trans hh.lines_subset))
  have e : h '' lineTubes m 0 = h '' K ∪ lineTubes m 0 \ B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxB : x ∈ B
      · exact .inl ⟨x, ⟨hx, Metric.ball_subset_closedBall hxB⟩, rfl⟩
      · rw [hid x fun hxC => hxB (hr hxC)]
        exact .inr ⟨hx, hxB⟩
    · rintro (⟨x, hx, rfl⟩ | hy)
      · exact ⟨x, hx.1, rfl⟩
      · exact ⟨y, hy.1, hid y fun hyC => hy.2 (hr hyC)⟩
  have e' : A ∪ j '' (lineTubes m 0 \ B) = (A ∪ j '' lineTubes m 0) \ j '' B := by
    rw [union_sdiff_distrib, image_sdiff hj.injective,
      (hA.mono_right (image_subset_range j B)).sdiff_eq_left]
  rw [e, image_union, union_left_comm, e']
  exact (hK.image hj.continuous).isClosed.union (hc.sdiff (hj.isOpenMap _ Metric.isOpen_ball))

end IsLineGerm

/-- `E` embeds space off the lines in the interior of `M`, keeping the orientation. -/
structure IsLineEmbedding (M : Cobordism g f) (E : Space → M.carrier) (m : ℕ) : Prop where
  continuousOn : ContinuousOn E (lineTubes m 0)ᶜ
  injOn : InjOn E (lineTubes m 0)ᶜ
  mem_interior : ∀ v ∉ lineTubes m 0, E v ∈ manifoldInterior 3 M.carrier
  carries : ∀ v ∉ lineTubes m 0, Carries spaceClass (localClass M.orientation) E v

/-- The maps `i` and `E'` present `N` as `M` with space off the lines in `E` replaced, by the
germ `h` on `U`, by space off the image of the lines. -/
structure IsFillingVia (M : Cobordism g f) (E : Space → M.carrier) (m : ℕ) (h : Space → Space)
    (U : Set Space) (N : Cobordism g f) (i : M.carrier → N.carrier) (E' : Space → N.carrier) :
    Prop where
  continuousOn_outside : ContinuousOn i (E '' Uᶜ)ᶜ
  injOn_outside : InjOn i (E '' Uᶜ)ᶜ
  continuousOn_inside : ContinuousOn E' (h '' lineTubes m 0)ᶜ
  injOn_inside : InjOn E' (h '' lineTubes m 0)ᶜ
  mem_interior : ∀ y ∉ h '' lineTubes m 0, E' y ∈ manifoldInterior 3 N.carrier
  carries : ∀ y ∉ h '' lineTubes m 0, Carries spaceClass (localClass N.orientation) E' y
  param : ∀ w, i (M.param w) = N.param w
  cover : i '' (E '' Uᶜ)ᶜ ∪ E' '' (h '' lineTubes m 0)ᶜ = univ
  glue : ∀ x ∉ E '' Uᶜ, ∀ y ∉ h '' lineTubes m 0,
    i x = E' y ↔ ∃ v ∈ U \ lineTubes m 0, x = E v ∧ y = h v

/-- `N` is a filling of the lines of `E` in `M` by the germ `h` on `U`. -/
def IsFilling (M : Cobordism g f) (E : Space → M.carrier) (m : ℕ) (h : Space → Space)
    (U : Set Space) (N : Cobordism g f) : Prop :=
  ∃ i E', IsFillingVia M E m h U N i E'

/-- The map `φ` carries the class `u` of the part `D` to the class zero of the part `S`. -/
def DiesUnder (D S : Set Space) (φ : Space → Space) (u : integralH1 D) : Prop :=
  ∃ Φ : C(D, S), (∀ x, (Φ x : Space) = φ x) ∧ integralH1.map Φ u = 0

/-- Whenever space is placed by `j` beside the closed set `A`, the classes off the changed part
that die under the germ `h` die under `h'` as well. -/
def Preserves (m : ℕ) (h h' : Space → Space) (V : Set Space) : Prop :=
  ∀ (j : Space → Space) (A : Set Space), IsOpenEmbedding j → Disjoint A (range j) →
    IsClosed (A ∪ j '' lineTubes m 0) →
    ∀ D ⊆ (j '' (Vᶜ ∪ lineTubes m 0) ∪ A)ᶜ, ∀ u : integralH1 D,
      DiesUnder D (A ∪ j '' (h '' lineTubes m 0))ᶜ (Function.extend j (j ∘ h) id) u →
      DiesUnder D (A ∪ j '' (h' '' lineTubes m 0))ᶜ (Function.extend j (j ∘ h') id) u

/-- The germ `h` puts no twist on a line: on some smaller domain the classes near the lines that
die off the lines die under `h` off their image. -/
def IsUntwisted (m : ℕ) (h : Space → Space) (U : Set Space) : Prop :=
  ∃ V ⊆ U, IsOpen V ∧ lineTubes m 0 ⊆ V ∧ IsCompact Vᶜ ∧
    ∀ D ⊆ V \ lineTubes m 0, ∀ u : integralH1 D,
      DiesUnder D (lineTubes m 0)ᶜ id u → DiesUnder D (h '' lineTubes m 0)ᶜ h u

/-- One forward surgery of degree `l` on classes. -/
def surgeryStep (l : ℕ) (a b : CobordismClass g f) : Prop :=
  ∃ A B : Cobordism g f, Quot.mk _ A = a ∧ Quot.mk _ B = b ∧ A.IsYkSurgery l B

variable {D S : Set Space} {φ φ' : Space → Space} {u : integralH1 D}

/-- Whether a class dies depends on the map on the part alone. -/
theorem DiesUnder.congr (h : DiesUnder D S φ u) (he : EqOn φ φ' D) : DiesUnder D S φ' u :=
  let ⟨Φ, hΦ, h0⟩ := h
  ⟨Φ, fun x => (hΦ x).trans (he x.2), h0⟩

variable {M N : Cobordism g f} {E : Space → M.carrier} {h h' h'' : Space → Space}
  {U U' V V' : Set Space}

/-- A germ that changes nothing keeps all classes. -/
theorem Preserves.refl (m : ℕ) (h : Space → Space) (V : Set Space) : Preserves m h h V :=
  fun _ _ _ _ _ _ _ _ hu => hu

/-- Keeping classes passes to smaller domains. -/
theorem Preserves.mono (hp : Preserves m h h' V) (hV : V' ⊆ V) : Preserves m h h' V' :=
  fun j A hj hA h1 D hD => hp j A hj hA h1 D (hD.trans
    (compl_subset_compl.2 (union_subset_union_left _
      (image_mono (union_subset_union_left _ (compl_subset_compl.2 hV))))))

/-- Keeping classes composes. -/
theorem Preserves.trans (hp : Preserves m h h' V) (hp' : Preserves m h' h'' V) :
    Preserves m h h'' V := fun j A hj hA h1 D hD u hu =>
  hp' j A hj hA h1 D hD u (hp j A hj hA h1 D hD u hu)

/-- A germ which keeps the classes of the identity is untwisted. -/
theorem IsUntwisted.of_preserves (hVU : V ⊆ U) (ho : IsOpen V) (hl : lineTubes m 0 ⊆ V)
    (hc : IsCompact Vᶜ) (hp : Preserves m id h V) : IsUntwisted m h U := by
  refine ⟨V, hVU, ho, hl, hc, fun D hD u hu => ?_⟩
  have he : ∀ k : Space → Space, Function.extend id (id ∘ k) id = k :=
    fun k => Function.extend_id (id ∘ k) id
  have key := hp id ∅ IsOpenEmbedding.id (empty_disjoint _)
    (by simpa using isClosed_lineTubes (m := m) 0) D (fun x hx => by
      simpa [mem_ofPred_eq] using ⟨(hD hx).1, (hD hx).2⟩) u
  simp only [empty_union, image_id, he] at key
  exact key hu

namespace IsFillingVia

variable {i : M.carrier → N.carrier} {E' : Space → N.carrier}

/-- A filling on a smaller domain. -/
theorem mono {γ : SlabTangle m 0} (hh : IsLineGerm γ h U)
    (hN : IsFillingVia M E m h U N i E') (hU : U' ⊆ U) (hl : lineTubes m 0 ⊆ U') :
    IsFillingVia M E m h U' N i E' := by
  have hsub : (E '' U'ᶜ)ᶜ ⊆ (E '' Uᶜ)ᶜ :=
    compl_subset_compl.2 (image_mono (compl_subset_compl.2 hU))
  refine ⟨hN.continuousOn_outside.mono hsub, hN.injOn_outside.mono hsub, hN.continuousOn_inside,
    hN.injOn_inside, hN.mem_interior, hN.carries, hN.param, eq_univ_of_forall fun z => ?_,
    fun x hx y hy => ?_⟩
  · rcases hN.cover.ge (mem_univ z) with ⟨x, hx, rfl⟩ | hz
    · by_cases hx' : x ∈ E '' U'ᶜ
      · obtain ⟨v, hv, rfl⟩ := hx'
        have hvL : v ∉ lineTubes m 0 := fun hm => hv (hl hm)
        have hvU : v ∈ U := not_not.1 fun hn => hx ⟨v, hn, rfl⟩
        exact .inr ⟨h v, hh.apply_notMem ⟨hvU, hvL⟩,
          ((hN.glue _ hx _ (hh.apply_notMem ⟨hvU, hvL⟩)).2 ⟨v, ⟨hvU, hvL⟩, rfl, rfl⟩).symm⟩
      · exact .inl ⟨x, hx', rfl⟩
    · exact .inr hz
  · rw [hN.glue x (hsub hx) y hy]
    refine ⟨fun ⟨v, hv, e, e'⟩ => ⟨v, ⟨?_, hv.2⟩, e, e'⟩,
      fun ⟨v, hv, e⟩ => ⟨v, ⟨hU hv.1, hv.2⟩, e⟩⟩
    exact not_not.1 fun hn => hx ⟨v, hn, e.symm⟩

/-- The cobordism itself is its filling by the identity. -/
theorem self (hE : IsLineEmbedding M E m) (hl : lineTubes m 0 ⊆ U) :
    IsFillingVia M E m id U M id E where
  continuousOn_outside := continuousOn_id
  injOn_outside := injOn_id _
  continuousOn_inside := by simpa using hE.continuousOn
  injOn_inside := by simpa using hE.injOn
  mem_interior y hy := hE.mem_interior y (by simpa using hy)
  carries y hy := hE.carries y (by simpa using hy)
  param _ := rfl
  cover := by
    rw [image_id, image_id]
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ E '' Uᶜ
    · exact .inr (image_mono (compl_subset_compl.2 hl) hz)
    · exact .inl hz
  glue x hx y hy := by
    constructor
    · rintro rfl
      exact ⟨y, ⟨not_not.1 fun hn => hx ⟨y, hn, rfl⟩, by simpa using hy⟩, rfl, rfl⟩
    · rintro ⟨v, -, rfl, rfl⟩
      rfl

end IsFillingVia

/-- The cobordism itself is a filling by the identity. -/
theorem isFilling_id (hE : IsLineEmbedding M E m) (hl : lineTubes m 0 ⊆ U) :
    IsFilling M E m id U M :=
  ⟨id, E, .self hE hl⟩

end FiniteTypeFoundations.Slots

end
