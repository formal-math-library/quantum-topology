import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.Sheet
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.VertexPaths

/-!
# Paths of sheets along changes of times

Sheets form a multi-simplicial space.  A sheet is pulled back along a change of its times, with a
frame that still raises the height where it vanishes.  When the change keeps the times before a
direction and moves the others only over the intervals of that direction, such a frame comes from
the old one by a shear along the earlier times.

## Main definitions

* `HigherFusion.Sheets.sheetSpace n`: the sheets as a multi-simplicial space.
* `HigherFusion.Sheets.Sheet.timeChange`: a sheet pulled back along a change of times.
* `HigherFusion.Sheets.Sheet.IsUpperChange`, `upperChange`: changes of the times from a direction.
* `HigherFusion.Sheets.Sheet.IsDiagonalChange`, `diagonalChange`: changes of each time by itself.

## Main results

* `HigherFusion.Sheets.π₀_mk_endAt`: the ends of a sheet over the interval are in one component.
-/

open CategoryTheory Simplicial Opposite Set Function Filter Canon Canon.Bordism
open scoped Topology
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

variable {n : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- The families of sheets over a simplex. -/
abbrev SheetFamily (k : Fin n → ℕ) (a : SimplexCategory) : Type :=
  {σ : StructuredFamily (fieldStructure (frameType n n)) 1 k a //
    ∃ S : Sheet k a.len, S.family = σ}

/-- The family of a sheet among these. -/
abbrev Sheet.member (S : Sheet k a.len) : SheetFamily k a :=
  ⟨S.family, S, rfl⟩

/-- A family of a sheet read along maps of interval indices and of parameters. -/
def SheetFamily.reindex (σ : SheetFamily k b) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (u : a ⟶ b) : SheetFamily k' a :=
  ⟨σ.1.reindex some g u, by
    obtain ⟨S, hS⟩ := σ.2
    exact ⟨S.reindex g u, (S.family_reindex g u).trans (congrArg (·.reindex some g u) hS)⟩⟩

/-- Reading a sheet along maps commutes with taking its family. -/
theorem Sheet.member_reindex (S : Sheet k b.len) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (u : a ⟶ b) : (S.reindex g u).member = S.member.reindex g u :=
  Subtype.ext (S.family_reindex g u)

/-- The sheets, as a multi-simplicial space. -/
def sheetSpace (n : ℕ) : MultiSimplicialSpace.{0} n where
  obj v :=
    { obj := fun L ↦ SheetFamily (fun i ↦ (v.unop i).len) L.unop
      map := fun f ↦ ↾fun σ ↦ σ.reindex (fun _ ↦ OrderHom.id) f.unop
      map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        Subtype.ext σ.1.reindex_id
      map_comp := fun f g ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext <| by
        refine Eq.trans ?_ (StructuredFamily.reindex_reindex σ.1 some (fun _ ↦ OrderHom.id) f.unop
          some (fun _ ↦ OrderHom.id) g.unop).symm
        rfl }
  map u :=
    { app := fun L ↦ ↾fun σ ↦ σ.reindex (fun i ↦ (u.unop i).toOrderHom) (𝟙 L.unop)
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext <| by
        refine (StructuredFamily.reindex_reindex σ.1 _ _ _ _ _ _).trans
          (Eq.trans ?_ (StructuredFamily.reindex_reindex σ.1 _ _ _ _ _ _).symm)
        rw [Category.comp_id, Category.id_comp]
        rfl }
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext σ.1.reindex_id)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext <| by
      refine Eq.trans ?_ (StructuredFamily.reindex_reindex σ.1 _ _ _ _ _ _).symm
      rw [Category.comp_id]
      rfl)

/-- A sheet over a point as a point of the space of sheets. -/
abbrev Sheet.point {v : MultiSimplex n}
    (S : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len) :
    ((sheetSpace n).obj (op v)) _⦋0⦌ :=
  show SheetFamily (fun i ↦ (v i).len) ⦋0⦌ from S.member

/-- The sheets over the ends of a sheet over the interval are in one component. -/
theorem π₀_mk_endAt {v : MultiSimplex n}
    (H : Sheet (fun i ↦ (v i).len) (⦋1⦌ : SimplexCategory).len)
    {S T : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len}
    (hS : (H.reindex (a := ⦋0⦌) (fun _ ↦ OrderHom.id) (SimplexCategory.δ 1)).family = S.family)
    (hT : (H.reindex (a := ⦋0⦌) (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0)).family = T.family) :
    SSet.π₀.mk S.point = SSet.π₀.mk T.point := by
  have h₁ : H.member.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) = S.member :=
    Subtype.ext ((H.family_reindex _ _).symm.trans hS)
  have h₀ : H.member.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) = T.member :=
    Subtype.ext ((H.family_reindex _ _).symm.trans hT)
  exact SSet.π₀.sound (SSet.Edge.mk (X := (sheetSpace n).obj (op v)) H.member h₁ h₀)

namespace Sheet

/-- The point of the old times over a point of the new ones. -/
def movedPoint (F : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ)
    (φ : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (x : (Fin n → ℝ) × TopologicalSimplex a.len) :
    (Fin n → ℝ) × TopologicalSimplex b.len :=
  (F x, φ x.2)

variable (S : Sheet k b.len) {J : IntervalGrid k' a.len}
  {F : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ}
  {φ : C(TopologicalSimplex a.len, TopologicalSimplex b.len)}

/-- The height after a change of times is smooth. -/
theorem smooth_moved (hF : IsSmoothAlongFibres F J.box)
    (hmap : MapsTo (movedPoint F φ) J.box S.grid.box) :
    IsSmoothAlongFibres (fun x ↦ S.height (movedPoint F φ x)) J.box :=
  (S.smooth.pullback φ.continuous).comp hF J.isOpen_box
    (S.grid.isOpen_box.preimage (continuous_fst.prodMk (φ.continuous.comp continuous_snd)))
    fun _ hx ↦ hmap hx

/-- The derivative of the height after a change of times. -/
theorem fibreDeriv_moved (hF : IsSmoothAlongFibres F J.box)
    (hmap : MapsTo (movedPoint F φ) J.box S.grid.box)
    {x : (Fin n → ℝ) × TopologicalSimplex a.len} (hx : x ∈ J.box) :
    fibreDeriv (fun x ↦ S.height (movedPoint F φ x)) x =
      (fibreDeriv S.height (movedPoint F φ x)).comp (fibreDeriv F x) :=
  (HasFDerivAt.comp (f := fun e ↦ F (e, x.2)) (g := fun e ↦ S.height (e, φ x.2)) x.1
    (S.smooth.hasFDerivAt (hmap hx)) (hF.hasFDerivAt hx)).fderiv

/-- The point of the old times moves continuously. -/
theorem continuousOn_movedPoint (hF : IsSmoothAlongFibres F J.box) :
    ContinuousOn (movedPoint F φ) J.box :=
  hF.continuousOn.prodMk (φ.continuous.comp continuous_snd).continuousOn

/-- A sheet pulled back along a change of times, with a given frame of the new times. -/
@[simps]
def timeChange (J : IntervalGrid k' a.len)
    (F : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ)
    (φ : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (B : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → Fin n → ℝ)
    (hF : IsSmoothAlongFibres F J.box) (hmap : MapsTo (movedPoint F φ) J.box S.grid.box)
    (hB : ContinuousOn B J.box) (hli : ∀ x ∈ J.box, LinearIndependent ℝ (B x))
    (hin : ∀ x ∈ J.box, S.height (movedPoint F φ x) = 0 →
      ∀ c : Fin n, (c : ℕ) + 1 = n →
        0 < fibreDeriv S.height (movedPoint F φ x) (fibreDeriv F x (B x c)))
    (hcross : ∀ x ∈ J.box, S.height (movedPoint F φ x) = 0 → ∀ i j,
      x.1 i ∈ Icc ((J i).lo j x.2) ((J i).hi j x.2) →
        ∃ c < i, fibreDeriv S.height (movedPoint F φ x) (fibreDeriv F x (Pi.single c 1)) ≠ 0) :
    Sheet k' a.len where
  grid := J
  height x := S.height (movedPoint F φ x)
  frame := B
  smooth := S.smooth_moved hF hmap
  bounded := S.bounded.imp fun _ hC _ hx ↦ hC _ (hmap hx)
  continuousOn_frame := hB
  frame_indep := hli
  inward x hx h0 c hc := by
    rw [S.fibreDeriv_moved hF hmap hx]
    exact hin x hx h0 c hc
  crosses x hx h0 i j hj := by
    rw [S.fibreDeriv_moved hF hmap hx]
    exact hcross x hx h0 i j hj

/-! ### Changes of the times from a direction on -/

/-- The part of a covector in the directions before `m`, as a vector. -/
def earlierPart (m : Fin n) (ω : (Fin n → ℝ) →L[ℝ] ℝ) : Fin n → ℝ :=
  fun c ↦ if c < m then ω (Pi.single c 1) else 0

/-- The shear along the earlier times which carries the covector `ω ∘ D` to `ω` where the height
`h` vanishes. -/
def shear (m : Fin n) (ω : (Fin n → ℝ) →L[ℝ] ℝ)
    (D : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (h : ℝ) (v : Fin n → ℝ) :
    Fin n → ℝ :=
  v + ((ω v - ω (D v)) / (ω (earlierPart m ω) + h ^ 2)) • earlierPart m ω

/-- A covector at the earlier part of itself is the square of that part. -/
theorem apply_earlierPart (m : Fin n) (ω : (Fin n → ℝ) →L[ℝ] ℝ) :
    ω (earlierPart m ω) = ∑ c, earlierPart m ω c ^ 2 := by
  conv_lhs => rw [← Finset.univ_sum_single (earlierPart m ω)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have e : Pi.single (M := fun _ : Fin n ↦ ℝ) c (earlierPart m ω c) =
      earlierPart m ω c • Pi.single c 1 := by
    rw [← Pi.single_smul]
    simp
  rw [e, map_smul, sq, smul_eq_mul]
  by_cases hc : c < m <;> simp [earlierPart, hc]

/-- A linear map which fixes the earlier times fixes the earlier part. -/
theorem apply_fixed_earlierPart {m : Fin n} {ω : (Fin n → ℝ) →L[ℝ] ℝ}
    {D : (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    (hD : ∀ c < m, D (Pi.single c 1) = Pi.single c 1) :
    D (earlierPart m ω) = earlierPart m ω := by
  conv_lhs => rw [← Finset.univ_sum_single (earlierPart m ω)]
  conv_rhs => rw [← Finset.univ_sum_single (earlierPart m ω)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have e : Pi.single (M := fun _ : Fin n ↦ ℝ) c (earlierPart m ω c) =
      earlierPart m ω c • Pi.single c 1 := by
    rw [← Pi.single_smul]
    simp
  rw [e, map_smul]
  by_cases hc : c < m
  · rw [hD c hc]
  · simp [earlierPart, hc]

/-- The shear is injective. -/
theorem shear_injective {m : Fin n} {ω : (Fin n → ℝ) →L[ℝ] ℝ}
    {D : (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    (hD : ∀ c < m, D (Pi.single c 1) = Pi.single c 1) (h : ℝ) :
    Injective (shear m ω D h) := by
  intro v w e
  have hE := apply_fixed_earlierPart (ω := ω) hD
  have hδ : ∀ v, ω (shear m ω D h v) - ω (D (shear m ω D h v)) = ω v - ω (D v) := fun v ↦ by
    simp [shear, hE]
  have hvw : ω v - ω (D v) = ω w - ω (D w) :=
    ((hδ v).symm.trans (congrArg (fun z ↦ ω z - ω (D z)) e)).trans (hδ w)
  simp only [shear, hvw] at e
  exact add_right_cancel e

/-- The shear is a linear map. -/
def shearLinear (m : Fin n) (ω : (Fin n → ℝ) →L[ℝ] ℝ)
    (D : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (h : ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ where
  toFun := shear m ω D h
  map_add' v w := by
    simp only [shear, map_add, add_sub_add_comm, add_div, add_smul]
    abel
  map_smul' c v := by
    simp only [shear, map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul, ← mul_sub,
      mul_div_assoc]

variable (J F φ) in
/-- A change of the times from `m` on of a sheet: it keeps the earlier times, near each point it
either moves nothing or lands over an interval of the direction `m`, and the intervals of each
direction go to intervals of it or of an earlier one. -/
structure IsUpperChange (m : Fin n) : Prop where
  smooth : IsSmoothAlongFibres F J.box
  mapsTo : MapsTo (movedPoint F φ) J.box S.grid.box
  fixed : ∀ x ∈ J.box, ∀ c < m, fibreDeriv F x (Pi.single c 1) = Pi.single c 1
  dichotomy : ∀ x ∈ J.box, (∀ᶠ y in 𝓝 x, fibreDeriv F y = ContinuousLinearMap.id ℝ _) ∨
    ∃ j, F x m ∈ Icc ((S.grid m).lo j (φ x.2)) ((S.grid m).hi j (φ x.2))
  cuts : ∀ x ∈ J.box, ∀ i j, x.1 i ∈ Icc ((J i).lo j x.2) ((J i).hi j x.2) →
    ∃ i' ≤ i, ∃ j', F x i' ∈ Icc ((S.grid i').lo j' (φ x.2)) ((S.grid i').hi j' (φ x.2))

variable (F φ) in
/-- The frame after a change of the times from `m` on. -/
def upperFrame (m : Fin n) (x : (Fin n → ℝ) × TopologicalSimplex a.len) :
    Fin n → Fin n → ℝ :=
  fun c ↦ shear m (fibreDeriv S.height (movedPoint F φ x)) (fibreDeriv F x)
    (S.height (movedPoint F φ x)) (S.frame (movedPoint F φ x) c)

variable {S}

/-- Over an interval of the direction `m`, an earlier time changes the height where it
vanishes. -/
theorem IsUpperChange.earlierPart_ne {m : Fin n} (h : S.IsUpperChange J F φ m)
    {x : (Fin n → ℝ) × TopologicalSimplex a.len} (hx : x ∈ J.box)
    (hj : ∃ j, F x m ∈ Icc ((S.grid m).lo j (φ x.2)) ((S.grid m).hi j (φ x.2))) :
    fibreDeriv S.height (movedPoint F φ x)
        (earlierPart m (fibreDeriv S.height (movedPoint F φ x))) +
      S.height (movedPoint F φ x) ^ 2 ≠ 0 := by
  obtain ⟨j, hj⟩ := hj
  rw [apply_earlierPart]
  intro e
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun c _ ↦ sq_nonneg _) (sq_nonneg _)] at e
  obtain ⟨c, hc, hne⟩ := S.crosses _ (h.mapsTo hx) (pow_eq_zero_iff two_ne_zero |>.1 e.2) m j hj
  have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ sq_nonneg _).1 e.1 c (Finset.mem_univ c)
  simp [earlierPart, hc, hne] at this

/-- The frame after a change of the times from `m` on varies continuously. -/
theorem IsUpperChange.continuousOn_upperFrame {m : Fin n} (h : S.IsUpperChange J F φ m) :
    ContinuousOn (S.upperFrame F φ m) J.box := by
  intro x hx
  refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun c ↦ ?_)
  have hnhds := J.isOpen_box.mem_nhds hx
  have hp := (continuousOn_movedPoint (φ := φ) h.smooth).continuousAt hnhds
  have hp' : ContinuousAt (fun y ↦ S.frame (movedPoint F φ y) c) x :=
    (((continuous_apply c).comp_continuousOn S.continuousOn_frame).continuousAt
      (S.grid.isOpen_box.mem_nhds (h.mapsTo hx))).comp hp
  rcases h.dichotomy x hx with hid | hj
  · refine hp'.congr (hid.mono fun y hy ↦ ?_)
    simp [upperFrame, shear, hy]
  · have hω : ContinuousAt (fun y ↦ fibreDeriv S.height (movedPoint F φ y)) x :=
      ((S.smooth.fibreDeriv S.grid.isOpen_box).continuousOn.continuousAt
        (S.grid.isOpen_box.mem_nhds (h.mapsTo hx))).comp hp
    have hh : ContinuousAt (fun y ↦ S.height (movedPoint F φ y)) x :=
      (S.smooth.continuousOn.continuousAt (S.grid.isOpen_box.mem_nhds (h.mapsTo hx))).comp hp
    have hD : ContinuousAt (fibreDeriv F) x :=
      (h.smooth.fibreDeriv J.isOpen_box).continuousOn.continuousAt hnhds
    have he : ContinuousAt
        (fun y ↦ earlierPart m (fibreDeriv S.height (movedPoint F φ y))) x :=
      continuousAt_pi.2 fun d ↦ by
        by_cases hd : d < m
        · simpa [earlierPart, hd] using hω.clm_apply continuousAt_const
        · simpa [earlierPart, hd] using continuousAt_const
    exact hp'.add ((((hω.clm_apply hp').sub (hω.clm_apply (hD.clm_apply hp'))).div
      ((hω.clm_apply he).add (hh.pow 2)) (h.earlierPart_ne hx hj)).smul he)

variable (S) in
/-- A sheet pulled back along a change of the times from `m` on. -/
def upperChange (m : Fin n) (h : S.IsUpperChange J F φ m) : Sheet k' a.len :=
  S.timeChange J F φ (S.upperFrame F φ m) h.smooth h.mapsTo h.continuousOn_upperFrame
    (fun x hx ↦ ((S.frame_indep _ (h.mapsTo hx)).map' (shearLinear m _ _ _)
      (LinearMap.ker_eq_bot.2 (shear_injective (h.fixed x hx) _)) :))
    (fun x hx h0 c hc ↦ by
      have hb := S.inward _ (h.mapsTo hx) h0 c hc
      rcases h.dichotomy x hx with hid | hj
      · simpa [upperFrame, shear, hid.self_of_nhds] using hb
      · have hne := h.earlierPart_ne hx hj
        rw [h0, zero_pow two_ne_zero, add_zero] at hne
        simpa [upperFrame, shear, h0, apply_fixed_earlierPart (h.fixed x hx),
          div_mul_cancel₀ _ hne] using hb)
    (fun x hx h0 i j hj ↦ by
      have low : ∀ c, c < m → c < i → fibreDeriv S.height (movedPoint F φ x) (Pi.single c 1) ≠ 0 →
          ∃ c < i, fibreDeriv S.height (movedPoint F φ x)
            (fibreDeriv F x (Pi.single c 1)) ≠ 0 := fun c hc hci hne ↦
        ⟨c, hci, by rwa [h.fixed x hx c hc]⟩
      obtain ⟨i', hi', j', hj'⟩ := h.cuts x hx i j hj
      obtain ⟨c, hc, hne⟩ := S.crosses _ (h.mapsTo hx) h0 i' j' hj'
      by_cases hcm : c < m
      · exact low c hcm (lt_of_lt_of_le hc hi') hne
      rcases h.dichotomy x hx with hid | ⟨j'', hj''⟩
      · exact ⟨c, lt_of_lt_of_le hc hi', by simpa [hid.self_of_nhds] using hne⟩
      · obtain ⟨d, hd, hne'⟩ := S.crosses _ (h.mapsTo hx) h0 m j'' hj''
        exact low d hd (hd.trans_le ((not_lt.1 hcm).trans (hc.le.trans hi'))) hne')

/-! ### Changes of each time by itself -/

variable (S) (J F φ) in
/-- A change of each time by itself, increasing, which takes intervals to intervals. -/
structure IsDiagonalChange (lam : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ) :
    Prop where
  smooth : IsSmoothAlongFibres F J.box
  mapsTo : MapsTo (movedPoint F φ) J.box S.grid.box
  continuousOn : ContinuousOn lam J.box
  pos : ∀ x ∈ J.box, ∀ i, 0 < lam x i
  deriv : ∀ x ∈ J.box, ∀ v i, fibreDeriv F x v i = lam x i * v i
  cuts : ∀ x ∈ J.box, ∀ i j, x.1 i ∈ Icc ((J i).lo j x.2) ((J i).hi j x.2) →
    ∃ j', F x i ∈ Icc ((S.grid i).lo j' (φ x.2)) ((S.grid i).hi j' (φ x.2))

variable (S) in
/-- A sheet pulled back along a change of each time by itself. -/
def diagonalChange (lam : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ)
    (h : S.IsDiagonalChange J F φ lam) : Sheet k' a.len :=
  S.timeChange J F φ (fun x c i ↦ (lam x i)⁻¹ * S.frame (movedPoint F φ x) c i)
    h.smooth h.mapsTo
    (continuousOn_pi.2 fun c ↦ continuousOn_pi.2 fun i ↦
      (((continuous_apply i).comp_continuousOn h.continuousOn).inv₀
        fun x hx ↦ (h.pos x hx i).ne').mul
      (((continuous_apply_apply (ρ := fun _ _ ↦ ℝ) c i).comp_continuousOn
        (S.continuousOn_frame.comp (continuousOn_movedPoint h.smooth) h.mapsTo)) :))
    (fun x hx ↦ by
      let L : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ :=
        LinearMap.pi fun i ↦ lam x i • LinearMap.proj i
      have e : (L ∘ fun c i ↦ (lam x i)⁻¹ * S.frame (movedPoint F φ x) c i) =
          S.frame (movedPoint F φ x) :=
        funext fun c ↦ funext fun i ↦ by simp [L, mul_inv_cancel_left₀ (h.pos x hx i).ne']
      exact LinearIndependent.of_comp L (e.symm ▸ S.frame_indep _ (h.mapsTo hx)))
    (fun x hx h0 c hc ↦ by
      convert S.inward _ (h.mapsTo hx) h0 c hc using 2
      funext i
      rw [h.deriv x hx, mul_inv_cancel_left₀ (h.pos x hx i).ne'])
    (fun x hx h0 i j hj ↦ by
      obtain ⟨j', hj'⟩ := h.cuts x hx i j hj
      obtain ⟨c, hc, hne⟩ := S.crosses _ (h.mapsTo hx) h0 i j' hj'
      refine ⟨c, hc, ?_⟩
      have e : fibreDeriv F x (Pi.single c 1) = lam x c • Pi.single c 1 := by
        funext r
        rw [h.deriv x hx]
        rcases eq_or_ne r c with rfl | hr <;> simp [*]
      rw [e, map_smul]
      exact smul_ne_zero (h.pos x hx c).ne' hne)

end Sheet

end HigherFusion.Sheets
