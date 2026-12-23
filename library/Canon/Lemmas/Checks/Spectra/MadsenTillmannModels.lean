import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmannTower
import Canon.CobordismProgram.InfiniteLoop
import Canon.CobordismProgram.MadsenTillmann
import Canon.Lemmas.StableHomotopy.ColimitDesc

/-!
# The two models of the Madsen–Tillmann spectra

The Madsen–Tillmann spectrum of a representation `ρ : H → O(n)` is formed from the orbit spaces
`(EH × V_n(ℝ^{q+n})) / H`, that of a map `θ : X → BO(n)` from the parts of `X` whose planes lie in
`ℝ^N`.  The first is the `n`-th shift of the second for `X = (EH × V_n(ℝ^∞)) / H`, the space of
pairs of a point of `BH` and an isometric embedding in `ℝ^∞` of the fibre of the vector bundle of
`ρ` there, with the image of the embedding as plane.  So the stable Madsen–Tillmann spectrum of a
symmetry type is a colimit of shifts of the spectra that stand for cobordism categories.

## Main results

* `Checks.MadsenTillmannModels.spectrumIso`: the isomorphism, for any space `P` with an action of
  `H` in place of `EH`.
* `Checks.MadsenTillmannModels.exists_iso_colimit_spectrumShift`: the stable spectrum.
-/

open CategoryTheory Matrix Topology CobordismProgram
open TopCat (finiteCoordinates finiteCoordinates_apply infiniteGrassmannian
  infiniteGrassmannianSpan)
open scoped unitInterval

noncomputable section

namespace Checks.MadsenTillmannModels

variable {n N q : ℕ}

/-! ### Frames of `ℝ^∞` -/

/-- The sequence of a vector of `ℝ^N` has its coordinates. -/
theorem finiteCoordinates_val (a : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    finiteCoordinates N a i = a i := by
  rw [finiteCoordinates_apply, dif_pos i.2]

/-- The scalar product of two vectors of `ℝ^N` is that of their sequences. -/
theorem linearCombination_finiteCoordinates (a b : EuclideanSpace ℝ (Fin N)) :
    Finsupp.linearCombination ℝ (finiteCoordinates N a) (finiteCoordinates N b) = inner ℝ a b := by
  refine (Finsupp.linearCombination_mapDomain ℝ _ _).trans ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change b i * finiteCoordinates N a i = inner ℝ (a i) (b i)
  rw [finiteCoordinates_val]
  rfl

/-- The orthonormal frames of `n` vectors of `ℝ^∞`. -/
def Frames (n : ℕ) : Type :=
  {v : Fin n → ℕ →₀ ℝ //
    ∀ k l, Finsupp.linearCombination ℝ (v k) (v l) = if k = l then 1 else 0}

/-- A frame of `ℝ^N` as a frame of `ℝ^∞`. -/
def ofFinite (w : {w : Fin n → EuclideanSpace ℝ (Fin N) // Orthonormal ℝ w}) : Frames n :=
  ⟨fun k => finiteCoordinates N (w.1 k), fun k l => by
    rw [linearCombination_finiteCoordinates]
    exact orthonormal_iff_ite.1 w.2 k l⟩

/-- The topology of the union of the Stiefel manifolds `V_n(ℝ^N)`. -/
instance : TopologicalSpace (Frames n) :=
  ⨆ N : ℕ, TopologicalSpace.coinduced (ofFinite (n := n) (N := N)) instTopologicalSpaceSubtype

/-- The Stiefel manifolds map continuously to the space of frames of `ℝ^∞`. -/
theorem continuous_ofFinite : Continuous (ofFinite (n := n) (N := N)) :=
  continuous_iff_coinduced_le.2
    (le_iSup (fun N => TopologicalSpace.coinduced (ofFinite (n := n) (N := N)) _) N)

/-- A map out of the space of frames of `ℝ^∞` is continuous if it is so on each Stiefel
manifold. -/
theorem continuous_of_comp_ofFinite {Y : Type*} [TopologicalSpace Y] {f : Frames n → Y}
    (h : ∀ N, Continuous fun w => f (ofFinite (n := n) (N := N) w)) : Continuous f :=
  continuous_iSup_dom.2 fun N => continuous_coinduced_dom.2 (h N)

/-- The coordinates of a frame are continuous. -/
theorem continuous_coordinate (k : Fin n) (i : ℕ) : Continuous fun v : Frames n => v.1 k i := by
  refine continuous_of_comp_ofFinite fun N => ?_
  simp only [ofFinite, finiteCoordinates_apply]
  split_ifs with h
  · exact (PiLp.continuous_apply 2 _ _).comp ((continuous_apply k).comp continuous_subtype_val)
  · exact continuous_const

/-- A frame whose vectors lie in `ℝ^N` is a frame of `ℝ^N`. -/
theorem exists_ofFinite_eq {v : Frames n} (h : ∀ k, v.1 k ∈ LinearMap.range (finiteCoordinates N)) :
    ∃ w, ofFinite (N := N) w = v := by
  choose w hw using h
  refine ⟨⟨w, orthonormal_iff_ite.2 fun k l => ?_⟩, Subtype.ext (funext hw)⟩
  rw [← linearCombination_finiteCoordinates, hw, hw, v.2]

/-- Every frame is a frame of some `ℝ^N`. -/
theorem exists_ofFinite (v : Frames n) : ∃ N, ∃ w, ofFinite (N := N) w = v := by
  let s := Finset.univ.sup fun k => (v.1 k).support.sup id
  refine ⟨s + 1, exists_ofFinite_eq fun k => ?_⟩
  refine ⟨WithLp.toLp 2 fun i => v.1 k i, Finsupp.ext fun i => ?_⟩
  rw [finiteCoordinates_apply]
  split_ifs with hi
  · rfl
  · by_contra h
    have h₁ : i ≤ (v.1 k).support.sup id :=
      Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 (Ne.symm h))
    have h₂ : (v.1 k).support.sup id ≤ s :=
      Finset.le_sup (f := fun k => (v.1 k).support.sup id) (Finset.mem_univ k)
    omega

/-- The plane of a frame. -/
def plane (v : Frames n) : infiniteGrassmannian n :=
  ⟨Submodule.span ℝ (Set.range v.1), by
    obtain ⟨N, w, rfl⟩ := exists_ofFinite v
    exact (infiniteGrassmannianSpan w).2⟩

/-- The plane depends continuously on the frame. -/
theorem continuous_plane : Continuous (plane (n := n)) :=
  continuous_of_comp_ofFinite fun N => continuous_iff_coinduced_le.2
    (le_iSup (fun N => TopologicalSpace.coinduced (infiniteGrassmannianSpan (n := n) (q := N)) _) N)

/-- The frame `v R`, with vectors `∑ l, R l k • v l`, for an orthogonal matrix `R`. -/
def rotate (R : orthogonalGroup (Fin n) ℝ) (v : Frames n) : Frames n :=
  ⟨fun k => ∑ l, (R : Matrix (Fin n) (Fin n) ℝ) l k • v.1 l, fun k l => by
    have h := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin n) ℝ).1 R.2) k) l
    have e : ∀ w : ℕ →₀ ℝ, Finsupp.linearCombination ℝ
        (⇑(∑ l, (R : Matrix (Fin n) (Fin n) ℝ) l k • v.1 l)) w =
          ∑ l, (R : Matrix (Fin n) (Fin n) ℝ) l k * Finsupp.linearCombination ℝ (v.1 l) w := by
      intro w
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Finset.mul_sum, mul_left_comm]
    rw [e]
    simp only [map_sum, map_smul, v.2, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simpa [Matrix.mul_apply, Matrix.one_apply, star_eq_conjTranspose] using h⟩

/-- The identity matrix does not move a frame. -/
theorem rotate_one (v : Frames n) : rotate 1 v = v :=
  Subtype.ext (funext fun k => by simp [rotate, Matrix.one_apply, ite_smul])

/-- The product of matrices acts by one factor after the other. -/
theorem rotate_mul (R S : orthogonalGroup (Fin n) ℝ) (v : Frames n) :
    rotate (R * S) v = rotate S (rotate R v) :=
  Subtype.ext (funext fun k => by
    simp only [rotate, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
      smul_smul, mul_comm]
    exact Finset.sum_comm)

/-- An orthogonal matrix acts continuously on the frames. -/
theorem continuous_rotate (R : orthogonalGroup (Fin n) ℝ) : Continuous (rotate R) := by
  refine continuous_of_comp_ofFinite fun N => ?_
  let f (w : {w : Fin n → EuclideanSpace ℝ (Fin N) // Orthonormal ℝ w}) (k : Fin n) :
      EuclideanSpace ℝ (Fin N) := ∑ l, (R : Matrix (Fin n) (Fin n) ℝ) l k • w.1 l
  have e : ∀ w k, finiteCoordinates N (f w k) = (rotate R (ofFinite w)).1 k := fun w k => by
    simp [f, rotate, ofFinite]
  have h : ∀ w, Orthonormal ℝ (f w) := fun w => orthonormal_iff_ite.2 fun k l => by
    rw [← linearCombination_finiteCoordinates, e, e, (rotate R (ofFinite w)).2]
  have hl : ∀ l, Continuous fun w : {w : Fin n → EuclideanSpace ℝ (Fin N) // Orthonormal ℝ w} =>
      w.1 l := fun l => (continuous_apply l).comp continuous_subtype_val
  have hf : Continuous f := continuous_pi fun k => continuous_finsetSum _ fun l _ =>
    (hl l).const_smul ((R : Matrix (Fin n) (Fin n) ℝ) l k)
  exact (continuous_ofFinite.comp (hf.subtype_mk h)).congr fun w => Subtype.ext (funext (e w))

/-- An orthogonal matrix does not change the plane of a frame. -/
theorem plane_rotate (R : orthogonalGroup (Fin n) ℝ) (v : Frames n) :
    plane (rotate R v) = plane v := by
  have key : ∀ (R : orthogonalGroup (Fin n) ℝ) (v : Frames n),
      (plane (rotate R v)).1 ≤ (plane v).1 := fun R v => Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    change ∑ l, (R : Matrix (Fin n) (Fin n) ℝ) l k • v.1 l ∈ Submodule.span ℝ (Set.range v.1)
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l)))
  refine Subtype.ext (le_antisymm (key R v) ?_)
  have h := key R⁻¹ (rotate R v)
  rwa [← rotate_mul, mul_inv_cancel, rotate_one] at h

/-! ### The base space -/

variable {H : Type} [Group H] (ρ : H →* orthogonalGroup (Fin n) ℝ) (P : Type)

/-- The space `P × V_n(ℝ^∞)`, on which `H` acts by `h • (p, v) = (h • p, v ρ(h)⁻¹)`. -/
def Total (_ρ : H →* orthogonalGroup (Fin n) ℝ) (P : Type) : Type := P × Frames n

instance [TopologicalSpace P] : TopologicalSpace (Total ρ P) := instTopologicalSpaceProd

section

variable [MulAction H P]

instance : MulAction H (Total ρ P) where
  smul h x := (h • x.1, rotate (ρ h⁻¹) x.2)
  one_smul x := Prod.ext (one_smul H x.1) (by
    change rotate (ρ 1⁻¹) x.2 = x.2
    rw [inv_one, map_one, rotate_one])
  mul_smul g h x := Prod.ext (mul_smul g h x.1) (by
    change rotate (ρ (g * h)⁻¹) x.2 = rotate (ρ g⁻¹) (rotate (ρ h⁻¹) x.2)
    rw [_root_.mul_inv_rev, map_mul, rotate_mul])

instance [TopologicalSpace P] [ContinuousConstSMul H P] : ContinuousConstSMul H (Total ρ P) :=
  ⟨fun h => ((continuous_const_smul h).comp continuous_fst).prodMk
    ((continuous_rotate _).comp continuous_snd)⟩

/-- The orbit space `(P × V_n(ℝ^∞)) / H`. -/
abbrev Base : Type := MulAction.orbitRel.Quotient H (Total ρ P)

/-- The map to `BO(n)` that takes the orbit of `(p, v)` to the plane of `v`. -/
def classify [TopologicalSpace P] : C(Base ρ P, infiniteGrassmannian n) :=
  ⟨Quotient.lift (fun x => plane x.2) (by
      rintro _ x ⟨h, rfl⟩
      exact plane_rotate _ _),
    (continuous_plane.comp continuous_snd).quotient_lift _⟩

end

/-! ### The disc bundles -/

/-- The coordinates of `ℝ^q ⊕ ℝ^n` in the order of `ℝ^{n+q}`, those of `ℝ^n` first. -/
def order (n q : ℕ) : Fin q ⊕ Fin n ≃ Fin (n + q) :=
  (Equiv.sumComm _ _).trans finSumFinEquiv

/-- A vector of `ℝ^q ⊕ ℝ^n` as a vector of `ℝ^{n+q}`. -/
def coord (f : Fin q ⊕ Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + q)) :=
  WithLp.toLp 2 (f ∘ (order n q).symm)

/-- The coordinates of a vector in the new order. -/
theorem coord_order (f : Fin q ⊕ Fin n → ℝ) (i : Fin q ⊕ Fin n) :
    coord f (order n q i) = f i := by
  simp [coord]

/-- Reordering back and forth does not change a vector. -/
theorem coord_comp_order (v : EuclideanSpace ℝ (Fin (n + q))) :
    coord (fun i => v (order n q i)) = v := by
  ext i
  simp [coord]

/-- The reordering keeps the scalar product. -/
theorem inner_coord (f g : Fin q ⊕ Fin n → ℝ) : inner ℝ (coord f) (coord g) = f ⬝ᵥ g := by
  rw [PiLp.inner_apply, ← (order n q).sum_comp]
  simp [coord_order, dotProduct, mul_comm]

/-- The columns of a product of matrices are combinations of columns. -/
theorem coord_mul (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) : coord (fun i => (A * R) i k) = ∑ l, R l k • coord fun i => A i l := by
  ext i
  simp [coord, Matrix.mul_apply, mul_comm]

/-- The reordering is continuous. -/
theorem continuous_coord : Continuous (coord : (Fin q ⊕ Fin n → ℝ) → _) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)

variable {ρ P}

/-- The frame of `ℝ^{n+q}` of a point of the disc bundle over the Stiefel manifold. -/
def frame (x : StiefelThom.Disc P true q n n) :
    {v : Fin n → EuclideanSpace ℝ (Fin (n + q)) // Orthonormal ℝ v} :=
  ⟨fun k => coord fun i => x.1.2.1 i k, orthonormal_iff_ite.2 fun k l => by
    rw [inner_coord]
    have h := congrFun (congrFun x.2.1 k) l
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using h⟩

variable (ρ) in
/-- The point of `P × V_n(ℝ^∞)` under a point of the disc bundle, with the vector. -/
def toPair (x : StiefelThom.Disc P true q n n) :
    Total ρ P × EuclideanSpace ℝ (Fin (n + q)) :=
  ((x.1.1, ofFinite (frame x)), coord x.1.2.2)

/-- The point, the matrix and the vector that a point of `(P × V_n(ℝ^∞)) × ℝ^{n+q}` has in the
first coordinates. -/
def fromPair (y : Total ρ P × EuclideanSpace ℝ (Fin (n + q))) :
    P × Matrix (Fin q ⊕ Fin n) (Fin n) ℝ × (Fin q ⊕ Fin n → ℝ) :=
  (y.1.1, fun i k => y.1.2.1 k (order n q i), fun i => y.2 (order n q i))

/-- A point of the disc bundle is determined by its image. -/
theorem fromPair_toPair (x : StiefelThom.Disc P true q n n) : fromPair (toPair ρ x) = x.1 := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i k
    exact (finiteCoordinates_val _ _).trans (coord_order _ _)
  · funext i
    exact coord_order _ _

/-- The action of the group on the disc bundle over the Stiefel manifold. -/
theorem toPair_smul [MulAction H P] (h : H) (x : StiefelThom.Disc P true q n n) :
    toPair ρ (StiefelThom.Disc.smul ρ h x) = (h • (toPair ρ x).1, (toPair ρ x).2) := by
  refine Prod.ext (Prod.ext rfl (Subtype.ext (funext fun k => ?_))) rfl
  refine (congrArg (finiteCoordinates (n + q))
    (coord_mul x.1.2.1 (ρ h⁻¹ : Matrix (Fin n) (Fin n) ℝ) k)).trans ?_
  simp only [map_sum, map_smul]
  rfl

variable [TopologicalSpace P]

/-- The disc bundle over the Stiefel manifold has the topology of a subspace of
`(P × V_n(ℝ^∞)) × ℝ^{n+q}`. -/
theorem isInducing_toPair :
    IsInducing (toPair ρ : StiefelThom.Disc P true q n n → _) := by
  have hv : Continuous fun x : StiefelThom.Disc P true q n n => x.1 := continuous_subtype_val
  have hf : Continuous (frame : StiefelThom.Disc P true q n n → _) :=
    Continuous.subtype_mk (continuous_pi fun k => continuous_coord.comp
      (continuous_pi fun i => (continuous_apply k).comp ((continuous_apply i).comp hv.snd.fst))) _
  have hF : Continuous (fromPair : Total ρ P × EuclideanSpace ℝ (Fin (n + q)) → _) := by
    refine (continuous_fst.comp continuous_fst).prodMk (Continuous.prodMk ?_ ?_)
    · exact continuous_pi fun i => continuous_pi fun k =>
        (continuous_coordinate k _).comp (continuous_snd.comp continuous_fst)
    · exact continuous_pi fun i => (PiLp.continuous_apply 2 _ _).comp continuous_snd
  have hc : Continuous (toPair ρ : StiefelThom.Disc P true q n n → _) :=
    (hv.fst.prodMk (continuous_ofFinite.comp hf)).prodMk (continuous_coord.comp hv.snd.snd)
  refine IsInducing.of_comp hc hF ?_
  rw [show fromPair ∘ toPair ρ = (Subtype.val : StiefelThom.Disc P true q n n → _) from
    funext fromPair_toPair]
  exact IsInducing.subtypeVal

variable [MulAction H P]

variable (ρ) in
/-- The orbit of a point of the disc bundle over the Stiefel manifold, with its vector. -/
def toDisc (x : StiefelThom.Disc P true q n n) :
    MadsenTillmann.Disc (classify ρ P) (n + q) :=
  ⟨(Quotient.mk _ (toPair ρ x).1, coord x.1.2.2),
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩),
    fun w hw => by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨k, rfl⟩ := hw
        have h := congrFun (x.2.2.1 rfl) k
        have e : ∑ i : Fin (n + q), coord x.1.2.2 i *
            finiteCoordinates (n + q) (coord fun i => x.1.2.1 i k) i =
            inner ℝ (coord fun i => x.1.2.1 i k) (coord x.1.2.2) := by
          simp only [finiteCoordinates_val, PiLp.inner_apply]
          rfl
        refine e.trans ((inner_coord _ _).trans ?_)
        exact h
      | zero => simp
      | add u v _ _ hu hv => simp [mul_add, Finset.sum_add_distrib, hu, hv]
      | smul c u _ hu => simp [mul_left_comm _ c, ← Finset.mul_sum, hu],
    by
      have h : ‖coord x.1.2.2‖ ^ 2 ≤ 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_coord]
        exact x.2.2.2
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 h⟩

/-- A point of `(P × V_n(ℝ^∞)) × ℝ^{n+q}` over the disc bundle of the orbit space comes from the
disc bundle over the Stiefel manifold. -/
theorem exists_toPair_eq {y : Total ρ P × EuclideanSpace ℝ (Fin (n + q))}
    {z : MadsenTillmann.Disc (classify ρ P) (n + q)} (h : (Quotient.mk _ y.1, y.2) = z.1) :
    ∃ x : StiefelThom.Disc P true q n n, toPair ρ x = y := by
  obtain ⟨⟨p, v⟩, u⟩ := y
  obtain ⟨z, h₁, h₂, h₃⟩ := z
  obtain rfl : (Quotient.mk _ (p, v), u) = z := h
  obtain ⟨w, rfl⟩ := exists_ofFinite_eq (v := v) fun k => h₁ (Submodule.subset_span ⟨k, rfl⟩)
  let A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ := Matrix.of fun i k => w.1 k (order n q i)
  let f : Fin q ⊕ Fin n → ℝ := fun i => u (order n q i)
  have hA : ∀ k, coord (fun i => A i k) = w.1 k := fun k => coord_comp_order _
  have hf : coord f = u := coord_comp_order _
  refine ⟨⟨(p, A, f), ?_, fun _ => ?_, ?_⟩, ?_⟩
  · ext k l
    refine Eq.trans ?_ (orthonormal_iff_ite.1 w.2 k l)
    rw [← hA, ← hA, inner_coord]
    rfl
  · funext k
    have h := h₂ _ (Submodule.subset_span (Set.mem_range_self k))
    refine Eq.trans ?_ h
    refine ((inner_coord _ _).symm.trans (congrArg₂ (inner ℝ) (hA k) hf)).trans ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (u i * ·) (finiteCoordinates_val _ i).symm
  · change f ⬝ᵥ f ≤ 1
    rw [← inner_coord, hf, real_inner_self_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) h₃
  · exact Prod.ext (Prod.ext rfl (congrArg ofFinite (Subtype.ext (funext hA)))) hf

/-- The disc bundle over the Stiefel manifold maps onto that over the orbit space. -/
theorem surjective_toDisc :
    Function.Surjective (toDisc ρ : StiefelThom.Disc P true q n n → _) := fun z => by
  obtain ⟨⟨⟨y⟩, u⟩, hz⟩ := z
  obtain ⟨x, hx⟩ := exists_toPair_eq (ρ := ρ) (y := (y, u)) (z := ⟨(Quotient.mk _ y, u), hz⟩) rfl
  refine ⟨x, Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact congrArg (fun y => (Quotient.mk _ y.1 : Base ρ P)) hx
  · exact congrArg (fun y : Total ρ P × EuclideanSpace ℝ (Fin (n + q)) => y.2) hx

/-- The map to the disc bundle over the orbit space is continuous. -/
theorem continuous_toDisc :
    Continuous (toDisc ρ : StiefelThom.Disc P true q n n → _) :=
  Continuous.subtype_mk ((continuous_quotient_mk'.comp
    (continuous_fst.comp (isInducing_toPair (ρ := ρ)).continuous)).prodMk
      (continuous_snd.comp (isInducing_toPair (ρ := ρ)).continuous)) _

/-- The disc bundle over the orbit space has the quotient topology. -/
theorem isOpenMap_toDisc [ContinuousConstSMul H P] :
    IsOpenMap (toDisc ρ : StiefelThom.Disc P true q n n → _) := fun U hU => by
  obtain ⟨V, hV, rfl⟩ := (isInducing_toPair (ρ := ρ)).isOpen_iff.1 hU
  have h : IsOpen (Prod.map (Quotient.mk _ : Total ρ P → Base ρ P) id '' V) :=
    ((isOpenMap_quotient_mk'_mul (Γ := H) (T := Total ρ P)).prodMap IsOpenMap.id) V hV
  have e : toDisc ρ '' (toPair ρ ⁻¹' V) = Subtype.val ⁻¹'
      (Prod.map (Quotient.mk _ : Total ρ P → Base ρ P) id '' V) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩
    · rintro ⟨y, hy, hz⟩
      obtain ⟨x, rfl⟩ := exists_toPair_eq hz
      exact ⟨x, hy, Subtype.ext hz⟩
  rw [e]
  exact h.preimage continuous_subtype_val

/-- Two points of the disc bundle over the Stiefel manifold have one image exactly when they lie
in one orbit. -/
theorem toDisc_eq_iff {x x' : StiefelThom.Disc P true q n n} :
    toDisc ρ x = toDisc ρ x' ↔ ∃ h : H, StiefelThom.Disc.smul ρ h x = x' := by
  constructor
  · intro e
    have e₁ := congrArg (fun z : MadsenTillmann.Disc (classify ρ P) (n + q) => z.1) e.symm
    obtain ⟨h, hh⟩ := Quotient.exact (Prod.mk.inj e₁).1
    refine ⟨h, Subtype.ext ?_⟩
    rw [← fromPair_toPair (ρ := ρ), toPair_smul, ← fromPair_toPair (ρ := ρ)]
    exact congrArg fromPair (Prod.ext hh (Prod.mk.inj e₁).2.symm)
  · rintro ⟨h, rfl⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    refine Eq.trans ?_ (congrArg (fun y => (Quotient.mk _ y.1 : Base ρ P)) (toPair_smul h x)).symm
    exact Quotient.sound ⟨h⁻¹, inv_smul_smul h _⟩

/-! ### The Thom spaces -/

/-- The points of the disc bundle with a point added that have one class in the Thom space are
equal or collapsed. -/
theorem quot_mk_eq_iff {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian n)}
    {a b : MadsenTillmann.Disc θ N ⊕ Unit} :
    (Quot.mk _ a : MadsenTillmann.ThomSpace θ N) = Quot.mk _ b ↔
      a = b ∨ ((∀ z, a = .inl z → ‖z.1.2‖ = 1) ∧ ∀ z, b = .inl z → ‖z.1.2‖ = 1) := by
  classical
  let f : MadsenTillmann.Disc θ N ⊕ Unit → Option (MadsenTillmann.Disc θ N) :=
    Sum.elim (fun z => if ‖z.1.2‖ = 1 then none else some z) fun _ => none
  constructor
  · intro h
    have hf : f a = f b := congrArg (Quot.lift f (by
      rintro _ _ ⟨z, rfl, rfl, hz⟩
      exact if_pos hz)) h
    rcases a with a | a <;> rcases b with b | b
    · by_cases ha : ‖a.1.2‖ = 1 <;> by_cases hb : ‖b.1.2‖ = 1 <;> simp_all [f]
    · simp_all [f]
    · simp_all [f]
    · exact Or.inl rfl
  · have key : ∀ a : MadsenTillmann.Disc θ N ⊕ Unit, (∀ z, a = .inl z → ‖z.1.2‖ = 1) →
        (Quot.mk _ a : MadsenTillmann.ThomSpace θ N) = MadsenTillmann.ThomSpace.base θ N := by
      rintro (a | a) ha
      · exact MadsenTillmann.ThomSpace.mk_eq_base θ (ha a rfl)
      · rfl
    rintro (rfl | ⟨ha, hb⟩)
    · rfl
    · exact (key a ha).trans (key b hb).symm

/-- The vector keeps its length. -/
theorem norm_toDisc (x : StiefelThom.Disc P true q n n) :
    ‖(toDisc ρ x).1.2‖ = 1 ↔ x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := by
  rw [← inner_coord, real_inner_self_eq_norm_sq]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).symm

variable (ρ P) in
/-- The map of the disc bundle over the Stiefel manifold to the Thom space over the orbit space. -/
def toThom (q : ℕ) (a : StiefelThom.Disc P true q n n ⊕ Unit) :
    MadsenTillmann.ThomSpace (classify ρ P) (n + q) :=
  Quot.mk _ (Sum.map (toDisc ρ) id a)

/-- The map to the Thom space is a quotient map. -/
theorem isQuotientMap_toThom [ContinuousConstSMul H P] : IsQuotientMap (toThom ρ P q) :=
  isQuotientMap_quot_mk.comp ((isOpenMap_toDisc.sumMap IsOpenMap.id).isQuotientMap
    (continuous_toDisc.sumMap continuous_id) (surjective_toDisc.sumMap Function.surjective_id))

/-- Two points have one class in the Thom space over the orbit space exactly when they have one
class in the Stiefel model. -/
theorem toThom_eq_iff {a b : StiefelThom.Disc P true q n n ⊕ Unit} :
    toThom ρ P q a = toThom ρ P q b ↔ StiefelThom.Rel ρ a b := by
  have hc : ∀ a : StiefelThom.Disc P true q n n ⊕ Unit,
      (∀ z, Sum.map (toDisc ρ) (id : Unit → Unit) a = .inl z → ‖z.1.2‖ = 1) ↔
        StiefelThom.IsCollapsed a := by
    rintro (x | u)
    · refine ⟨fun h => (norm_toDisc x).1 (h _ rfl), fun h z hz => ?_⟩
      obtain rfl : toDisc ρ x = z := Sum.inl_injective hz
      exact (norm_toDisc x).2 h
    · exact ⟨fun _ => trivial, fun _ z h => (Sum.inr_ne_inl h).elim⟩
  refine quot_mk_eq_iff.trans ?_
  rw [hc, hc, or_comm]
  refine or_congr Iff.rfl ?_
  rcases a with x | u <;> rcases b with x' | u'
  · simp [toDisc_eq_iff]
  · simp
  · simp
  · simp

/-- **The Thom spaces of the two models are homeomorphic.** -/
def thomHomeomorph [ContinuousConstSMul H P] (q : ℕ) :
    StiefelThom.Space ρ P true n q ≃ₜ MadsenTillmann.ThomSpace (classify ρ P) (n + q) :=
  (Equiv.ofBijective (Quotient.lift (toThom ρ P q) fun _ _ h => toThom_eq_iff.2 h)
    ⟨Quotient.ind₂ fun _ _ h => Quotient.sound (toThom_eq_iff.1 h),
      Quotient.lift_surjective _ _ isQuotientMap_toThom.surjective⟩).toHomeomorph fun s =>
        (isQuotientMap_quotient_mk'.isOpen_preimage
          (s := (Quotient.lift (toThom ρ P q) fun _ _ h => toThom_eq_iff.2 h) ⁻¹' s)).symm.trans
            isQuotientMap_toThom.isOpen_preimage

/-! ### The spectra -/

/-- A new coordinate of `ℝ^q` is the last coordinate of `ℝ^{n+q}`. -/
theorem coord_snoc (f : Fin q ⊕ Fin n → ℝ) (a : ℝ) :
    coord (StiefelThom.snoc f a) = WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (coord f) a) := by
  have hlast : order n (q + 1) (Sum.inl (Fin.last q)) = Fin.last (n + q) := Fin.ext rfl
  have hcast : ∀ i : Fin q ⊕ Fin n,
      order n (q + 1) (Sum.map Fin.castSucc id i) = (order n q i).castSucc := by
    rintro (i | j) <;> exact Fin.ext rfl
  ext i
  refine Fin.lastCases (n := n + q) ?_ (fun j => ?_) i
  · rw [← hlast, coord_order, StiefelThom.snoc_inl_last, hlast]
    simp
  · obtain ⟨j, rfl⟩ := (order n q).surjective j
    rw [← hcast, coord_order, StiefelThom.snoc_map, hcast]
    simp [coord_order]

/-- A vector of `ℝ^N` with a zero added is the same sequence. -/
theorem finiteCoordinates_snoc (v : EuclideanSpace ℝ (Fin N)) :
    finiteCoordinates (N + 1) (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) v 0)) =
      finiteCoordinates N v := by
  ext i
  rw [finiteCoordinates_apply, finiteCoordinates_apply]
  rcases lt_trichotomy i N with h | rfl | h
  · rw [dif_pos h, dif_pos (by omega)]
    exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ (⟨i, h⟩ : Fin N)
  · rw [dif_neg (lt_irrefl i), dif_pos (by omega)]
    exact Fin.snoc_last (α := fun _ => ℝ) _ _
  · rw [dif_neg (by omega), dif_neg (by omega)]

/-- The structure maps of the two models correspond. -/
theorem toDisc_raise (t : I) (x : StiefelThom.Disc P true q n n) :
    toDisc ρ (StiefelThom.Disc.raise t x) =
      MadsenTillmann.raise (classify ρ P) t (toDisc ρ x) := by
  refine Subtype.ext (Prod.ext (congrArg (Quotient.mk _)
    (Prod.ext rfl (Subtype.ext (funext fun k => ?_)))) ?_)
  swap
  · exact coord_snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1)
  have e : (fun i => StiefelThom.snocRow x.1.2.1 i k) =
      StiefelThom.snoc (fun i => x.1.2.1 i k) 0 := by
    funext i
    rcases i with i | j
    · induction i using Fin.lastCases <;> simp
    · simp
  refine (congrArg (fun f => finiteCoordinates (n + (q + 1)) (coord f)) e).trans ?_
  exact (congrArg (finiteCoordinates (n + (q + 1))) (coord_snoc _ _)).trans
    (finiteCoordinates_snoc _)

/-- A map of spectra that is a homeomorphism on every space is an isomorphism. -/
def isoOfHomeomorph {X Y : SequentialSpectrum.{0}} (f : X ⟶ Y) (e : ∀ q, X.space q ≃ₜ Y.space q)
    (h : ∀ q x, SequentialSpectrum.Hom.app f q x = e q x) : X ≅ Y where
  hom := f
  inv :=
    { app := fun q => ⟨(e q).symm, (e q).symm.continuous⟩
      app_base := fun q => (e q).symm_apply_eq.2 ((f.app_base q).symm.trans (h q _))
      app_structMap := fun q t y => (e (q + 1)).symm_apply_eq.2 (by
        refine Eq.trans ?_ ((f.app_structMap q t ((e q).symm y)).symm.trans (h (q + 1) _))
        refine congrArg (fun y => Y.structMap q (t, y)) ?_
        exact ((h q _).trans ((e q).apply_symm_apply y)).symm) }
  hom_inv_id := SequentialSpectrum.hom_ext fun q x =>
    (congrArg (e q).symm (h q x)).trans ((e q).symm_apply_apply x)
  inv_hom_id := SequentialSpectrum.hom_ext fun q y => (h q _).trans ((e q).apply_symm_apply y)

variable (ρ P) in
/-- **The Thom spectrum of the Stiefel model is the `n`-th shift of the spectrum of the
cobordism category.** -/
def spectrumIso [ContinuousConstSMul H P] :
    StiefelThom.spectrum ρ P true n ≅ spectrumShift (madsenTillmann (classify ρ P)) n :=
  isoOfHomeomorph
    { app := fun q => ⟨thomHomeomorph q, (thomHomeomorph q).continuous⟩
      app_base := fun _ => rfl
      app_structMap := fun q t => Quotient.ind fun a => by
        rcases a with x | u
        · exact congrArg (MadsenTillmann.ThomSpace.mk _) (toDisc_raise t x)
        · rfl } thomHomeomorph fun _ _ => rfl

/-- The suspended Madsen–Tillmann spectrum `Σⁿ MTH` of a representation `ρ : H → O(n)` is the
`n`-th shift of the Madsen–Tillmann spectrum of the map `(EH × V_n(ℝ^∞)) / H → BO(n)`. -/
def suspensionIso [TopologicalSpace H] [IsTopologicalGroup H]
    (ρ : H →ₜ* orthogonalGroup (Fin n) ℝ) :
    SequentialSpectrum.madsenTillmannSuspension ρ ≅
      spectrumShift (madsenTillmann (classify (ρ : H →* orthogonalGroup (Fin n) ℝ)
        (MilnorJoin H))) n :=
  spectrumIso _ _

/-- **The stable Madsen–Tillmann spectrum of a symmetry type** is the colimit of the sequence of
the shifts `Σᵐ MTθ_m(m)` of the Madsen–Tillmann spectra of the maps `θ_m` from
`(EH_m × V_m(ℝ^∞)) / H_m` to `BO(m)`, for `m = n + k`, along the stabilisation maps. -/
theorem exists_iso_colimit_spectrumShift [TopologicalSpace H] {S : SymmetryType n H}
    (T : S.Stabilization) :
    ∃ (g : ∀ k : ℕ, spectrumShift (madsenTillmann (classify (T.ρ k) (MilnorJoin (T.group k))))
          (n + k : ℕ) ⟶ spectrumShift (madsenTillmann (classify (T.ρ (k + 1))
            (MilnorJoin (T.group (k + 1))))) (n + (k + 1) : ℕ))
      (e : T.madsenTillmann ≅ SequentialSpectrum.colimit _ g),
      (∀ k, (suspensionIso (T.continuousRep k)).hom ≫ g k =
        T.suspensionMap k ≫ (suspensionIso (T.continuousRep (k + 1))).hom) ∧
      ∀ k, T.stabilization k ≫ e.hom =
        (suspensionIso (T.continuousRep k)).hom ≫ SequentialSpectrum.colimitIncl _ g k := by
  let i k := suspensionIso (T.continuousRep k)
  have h : ∀ k, (i k).hom ≫ (i k).inv ≫ T.suspensionMap k ≫ (i (k + 1)).hom =
      T.suspensionMap k ≫ (i (k + 1)).hom := fun k => Iso.hom_inv_id_assoc _ _
  obtain ⟨e, he⟩ := SequentialSpectrum.exists_iso_colimit T.madsenTillmannSuspension
    T.suspensionMap (fun k => (i k).inv ≫ T.suspensionMap k ≫ (i (k + 1)).hom) i h
  exact ⟨_, e, h, he⟩

end Checks.MadsenTillmannModels
