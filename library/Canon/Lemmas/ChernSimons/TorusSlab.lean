/-
The bundle of the lattice over the two-torus.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.ChernSimons.LatticeData
import Canon.Lemmas.ChernSimons.TorusCylinder

/-!
# The bundle of the lattice over the two-torus

The preimage of the two-torus `{0} × T²` under the covering `ℝ³ → T³` consists of one plane for
each integer. It is a smooth bundle of the lattice.

## Main definitions

* `ChernSimons.ThreeLattice.slab`: the bundle.

## Main results

* `ChernSimons.ThreeLattice.isSmooth_slab`
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.ThreeLattice

attribute [local instance] charts lieGroup

/-- The first coordinate of an element of the lattice, an integer. -/
def coord (g : Lattice) : ℤ := ⌊vec g 0⌋

/-- The other coordinates of an element of the lattice. -/
def tail (g : Lattice) : EuclideanSpace ℝ (Fin 2) := !₂[vec g 1, vec g 2]

/-- The coordinates of an element of the lattice are integers. -/
theorem exists_int_vec (g : Lattice) (i : Fin 3) : ∃ n : ℤ, vec g i = n :=
  FlatTorus.mem_ker_projHom.1 (Multiplicative.toAdd g).2 i

/-- The first coordinate is the integer. -/
theorem coe_coord (g : Lattice) : (coord g : ℝ) = vec g 0 := by
  obtain ⟨n, hn⟩ := exists_int_vec g 0
  rw [coord, hn, Int.floor_intCast]

/-- An element of the lattice is made of its coordinates. -/
theorem join_coord_tail (g : Lattice) : join ((coord g : ℝ), tail g) = vec g := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [join_zero, coe_coord]
  · rw [join_succ]
    fin_cases j <;> simp [tail]

/-- The first coordinate of a product is the sum. -/
theorem coord_mul (g h : Lattice) : coord (g * h) = coord g + coord h :=
  Int.cast_injective (α := ℝ) (by push_cast; simp [coe_coord, vec_mul])

/-- The other coordinates of a product are the sums. -/
theorem tail_mul (g h : Lattice) : tail (g * h) = tail g + tail h := by
  ext i
  fin_cases i <;> simp [tail, vec_mul]

/-- The vector of one is zero. -/
theorem vec_one : vec 1 = 0 := rfl

/-- The charts of the integers. -/
@[instance_reducible]
def intCharts : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℤ := ChartedSpace.ofDiscreteTopology

attribute [local instance] intCharts

/-- The integers are a manifold of dimension zero. -/
theorem isManifold_int : IsManifold (𝓡 0) ∞ ℤ :=
  IsManifold.of_discreteTopology (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) ∞

attribute [local instance] isManifold_int

/-- The total space of the bundle over the two-torus: a plane for each integer. -/
abbrev Slab : Type := EuclideanSpace ℝ (Fin 2) × ℤ

/-- The right action of the lattice. -/
@[instance_reducible]
def slabAction : MulAction Latticeᵐᵒᵖ Slab where
  smul g p := (p.1 - tail (unop g), p.2 - coord (unop g))
  one_smul p := by
    show (p.1 - tail 1, p.2 - coord 1) = p
    have h1 : tail 1 = 0 := by ext i; fin_cases i <;> simp [tail, vec_one]
    have h2 : coord 1 = 0 := by simp [coord, vec_one]
    rw [h1, h2, sub_zero, sub_zero]
  mul_smul g h p := by
    show (p.1 - tail (unop h * unop g), p.2 - coord (unop h * unop g)) =
      (p.1 - tail (unop h) - tail (unop g), p.2 - coord (unop h) - coord (unop g))
    rw [tail_mul, coord_mul, sub_add_eq_sub_sub, sub_add_eq_sub_sub]

attribute [local instance] slabAction

/-- The element of the lattice that moves the point `(s(proj z), 0)` to `(z, n)`, if `s` is a
section of the covering there, and one otherwise. -/
def fibreElement (s : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)) (p : Slab) : Lattice :=
  haveI := Classical.propDecidable
  if h : FlatTorus.proj (join (-(p.2 : ℝ), s (FlatTorus.proj p.1) - p.1)) = 0
    then Multiplicative.ofAdd ⟨_, h⟩ else 1

/-- The vector of that element. -/
theorem vec_fibreElement {s : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)} {p : Slab}
    (h : FlatTorus.proj (s (FlatTorus.proj p.1)) = FlatTorus.proj p.1) :
    vec (fibreElement s p) = join (-(p.2 : ℝ), s (FlatTorus.proj p.1) - p.1) := by
  have h' : FlatTorus.proj (join (-(p.2 : ℝ), s (FlatTorus.proj p.1) - p.1)) = 0 := by
    refine (FlatTorus.projHom_apply _).symm.trans (AddMonoidHom.mem_ker.1
      (FlatTorus.mem_ker_projHom.2 fun i => ?_))
    refine Fin.cases ⟨-p.2, by rw [join_zero]; push_cast; rfl⟩ (fun j => ?_) i
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 h j
    rw [join_succ]
    refine ⟨-n, ?_⟩
    push_cast
    show (s (FlatTorus.proj p.1)) j - p.1 j = _
    linarith [hn]
  rw [fibreElement, dif_pos h']
  rfl

/-- Elements of the lattice with the same vector are equal. -/
theorem vec_injective : Function.Injective vec := fun _ _ e =>
  Multiplicative.toAdd.injective (Subtype.ext e)

/-- The projection of the bundle. -/
def slabProj (p : Slab) : FlatTorus 2 := FlatTorus.proj p.1

/-- The action keeps the fibres. -/
theorem slabProj_smul (g : Latticeᵐᵒᵖ) (p : Slab) : slabProj (g • p) = slabProj p := by
  refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
  obtain ⟨n, hn⟩ := exists_int_vec (unop g) i.succ
  have ht : tail (unop g) i = vec (unop g) i.succ := by fin_cases i <;> simp [tail]
  refine ⟨n, ?_⟩
  show p.1 i - (p.1 - tail (unop g)) i = _
  simp [ht, hn]

/-- A point with the same image as `(s x, 0)` moved by `g`. -/
theorem slabProj_section {U : Set (FlatTorus 2)} {s : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)}
    (hsec : ∀ x ∈ U, FlatTorus.proj (s x) = x) {x : FlatTorus 2} (hx : x ∈ U) (g : Lattice) :
    slabProj (s x - tail g, -coord g) = x := by
  have h := slabProj_smul (op g) (s x, 0)
  rw [show ((op g : Latticeᵐᵒᵖ) • ((s x, 0) : Slab)) = (s x - tail g, -coord g) from
    Prod.ext rfl (zero_sub _)] at h
  exact h.trans (hsec x hx)

/-- A point is recovered from its image and its element of the lattice. -/
theorem section_fibreElement {s : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)} {p : Slab}
    (hp : FlatTorus.proj (s (slabProj p)) = slabProj p) :
    (s (slabProj p) - tail (fibreElement s p), -coord (fibreElement s p)) = p := by
  have h := vec_fibreElement hp
  rw [← join_coord_tail] at h
  refine Prod.ext ?_ ?_
  · ext i
    have hi := congrArg (fun v : Space => v i.succ) h
    simp only [join_succ] at hi
    show s (slabProj p) i - tail _ i = p.1 i
    rw [hi]
    simp [slabProj]
  · have h0 := congrArg (fun v : Space => v 0) h
    simp only [join_zero] at h0
    show -coord _ = p.2
    exact_mod_cast (neg_eq_iff_eq_neg.2 h0)

/-- The element of the lattice of a moved section point. -/
theorem fibreElement_section {U : Set (FlatTorus 2)} {s : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)}
    (hsec : ∀ x ∈ U, FlatTorus.proj (s x) = x) {x : FlatTorus 2} (hx : x ∈ U) (g : Lattice) :
    fibreElement s (s x - tail g, -coord g) = g := by
  have hp : FlatTorus.proj (s x - tail g) = x := slabProj_section hsec hx g
  apply vec_injective
  rw [vec_fibreElement (by rw [hp]; exact hsec x hx), hp]
  simp [join_coord_tail]

/-- The element of the lattice depends continuously on the point. -/
theorem continuousOn_fibreElement {U : Set (FlatTorus 2)}
    {s : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)} (hs : ContinuousOn s U)
    (hsec : ∀ x ∈ U, FlatTorus.proj (s x) = x) :
    ContinuousOn (fibreElement s) (slabProj ⁻¹' U) := by
  have hc : Continuous slabProj := (FlatTorus.contMDiff_proj 1).continuous.comp continuous_fst
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have hv : Continuous fun p : slabProj ⁻¹' U => vec (fibreElement s p) := by
    refine Continuous.congr ?_ fun p => (vec_fibreElement (hsec _ p.2)).symm
    refine join.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact (((continuous_of_discreteTopology (f := fun n : ℤ => (n : ℝ))).comp
        continuous_snd).comp continuous_subtype_val).neg
    · exact (hs.comp_continuous (hc.comp continuous_subtype_val) fun p => p.2).sub
        (continuous_fst.comp continuous_subtype_val)
  exact continuous_ofAdd.comp (continuous_induced_rng.2 hv)

/-- An equivariant trivialization over an open set with a section of the covering. -/
def trivialization {U : Set (FlatTorus 2)} (hU : IsOpen U)
    (s : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)) (hs : ContinuousOn s U)
    (hsec : ∀ x ∈ U, FlatTorus.proj (s x) = x) : Trivialization Lattice slabProj where
  toFun p := (slabProj p, fibreElement s p)
  invFun q := (s q.1 - tail q.2, -coord q.2)
  source := slabProj ⁻¹' U
  target := U ×ˢ Set.univ
  map_source' _ hp := ⟨hp, trivial⟩
  map_target' q hq := by
    show slabProj (s q.1 - tail q.2, -coord q.2) ∈ U
    rw [slabProj_section hsec hq.1 q.2]
    exact hq.1
  left_inv' p hp := section_fibreElement (hsec (slabProj p) hp)
  right_inv' q hq :=
    Prod.ext (slabProj_section hsec hq.1 q.2) (fibreElement_section hsec hq.1 q.2)
  open_source := hU.preimage ((FlatTorus.contMDiff_proj 1).continuous.comp continuous_fst)
  open_target := hU.prod isOpen_univ
  continuousOn_toFun :=
    ((FlatTorus.contMDiff_proj 1).continuous.comp continuous_fst).continuousOn.prodMk
      (continuousOn_fibreElement hs hsec)
  continuousOn_invFun :=
    ((hs.comp continuousOn_fst fun _ hq => hq.1).sub
      ((continuous_of_discreteTopology (f := tail)).comp continuous_snd).continuousOn).prodMk
      ((continuous_of_discreteTopology (f := fun g => -coord g)).comp continuous_snd).continuousOn
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The trivialization is equivariant. -/
theorem trivialization_smul {U : Set (FlatTorus 2)}
    (s : FlatTorus 2 → EuclideanSpace ℝ (Fin 2))
    (hsec : ∀ x ∈ U, FlatTorus.proj (s x) = x) {p : Slab} (hp : slabProj p ∈ U) (g : Lattice) :
    fibreElement s (op g • p) = fibreElement s p * g := by
  have hp' : slabProj (op g • p) ∈ U := by rwa [slabProj_smul]
  apply vec_injective
  rw [vec_mul, vec_fibreElement (hsec _ hp'), vec_fibreElement (hsec _ hp)]
  show join (-((p.2 - coord g : ℤ) : ℝ), s (slabProj (op g • p)) - (p.1 - tail g)) = _
  rw [slabProj_smul]
  conv_rhs => rw [← join_coord_tail g, ← map_add]
  congr 1
  refine Prod.ext ?_ ?_
  · show -((p.2 - coord g : ℤ) : ℝ) = -(p.2 : ℝ) + (coord g : ℝ)
    push_cast
    ring
  · show s (slabProj p) - (p.1 - tail g) = s (slabProj p) - p.1 + tail g
    abel

/-- The bundle of the lattice over the two-torus. -/
abbrev slab : PrincipalBundle.{0} Lattice (FlatTorus 2) where
  E := Slab
  mulAction := slabAction
  continuousSMul :=
    @ContinuousSMul.mk _ _ slabAction.toSMul _ _
      (Continuous.prodMk (f := fun q : Latticeᵐᵒᵖ × Slab => q.2.1 - tail (unop q.1))
        (g := fun q : Latticeᵐᵒᵖ × Slab => q.2.2 - coord (unop q.1))
        ((continuous_fst.comp continuous_snd).sub
          ((continuous_of_discreteTopology (f := tail)).comp (continuous_unop.comp continuous_fst)))
        ((continuous_snd.comp continuous_snd).sub
          ((continuous_of_discreteTopology (f := coord)).comp
            (continuous_unop.comp continuous_fst))))
  proj := slabProj
  proj_smul := slabProj_smul
  exists_trivialization b := by
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective b
    obtain ⟨Φ, hΦ, heq⟩ := FlatTorus.isLocalDiffeomorph_proj ∞ z
    have hsec : ∀ x ∈ Φ.target, FlatTorus.proj (Φ.symm x) = x := fun x hx =>
      (heq (Φ.symm.map_source hx)).trans (Φ.right_inv hx)
    exact ⟨trivialization Φ.open_target Φ.symm Φ.contMDiffOn_invFun.continuousOn hsec,
      heq hΦ ▸ Φ.map_source hΦ, fun p hp g => trivialization_smul Φ.symm
        hsec hp g⟩

/-- The bundle is smooth. -/
theorem isSmooth_slab : slab.IsSmooth (𝓡 2) (𝓡 0) ((𝓡 2).prod (𝓡 0)) where
  contMDiff_proj := (FlatTorus.contMDiff_proj ∞).comp contMDiff_fst
  exists_trivialization b := by
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective b
    obtain ⟨Φ, hΦ, heq⟩ := FlatTorus.isLocalDiffeomorph_proj ∞ z
    have hsec : ∀ x ∈ Φ.target, FlatTorus.proj (Φ.symm x) = x := fun x hx =>
      (heq (Φ.symm.map_source hx)).trans (Φ.right_inv hx)
    let e := trivialization Φ.open_target Φ.symm Φ.contMDiffOn_invFun.continuousOn hsec
    refine ⟨e, heq hΦ ▸ Φ.map_source hΦ, fun p hp g => trivialization_smul Φ.symm
        hsec hp g, fun p hp => ?_, fun y hy => ?_⟩
    · have hc : ContinuousAt (fun q => (e q).2) p :=
        continuous_snd.continuousAt.comp ((e.toOpenPartialHomeomorph.continuousOn p hp).continuousAt
          (e.open_source.mem_nhds hp))
      exact ((((FlatTorus.contMDiff_proj ∞).comp contMDiff_fst) p).prodMk
        ((contMDiffAt_const (c := (e p).2)).congr_of_eventuallyEq
          (hc.preimage_mem_nhds ((isOpen_discrete {(e p).2}).mem_nhds rfl)))).contMDiffWithinAt
    · have h1 : ContMDiffWithinAt ((𝓡 2).prod (𝓡 0)) (𝓡 2) ∞
          (fun q : FlatTorus 2 × Lattice => Φ.symm q.1) e.target y :=
        ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy.1)).comp y
          contMDiffAt_fst).contMDiffWithinAt
      exact (h1.sub
          ((contMDiff_of_discreteTopology (f := tail)).comp
          contMDiff_snd).contMDiffAt.contMDiffWithinAt).prodMk
        (((contMDiff_of_discreteTopology (f := fun g => -coord g)).comp
          contMDiff_snd).contMDiffAt.contMDiffWithinAt)
  contMDiff_smul :=
    ((contMDiff_fst.comp contMDiff_fst).sub
      ((contMDiff_of_discreteTopology (f := tail)).comp contMDiff_snd)).prodMk
      ((contMDiff_of_discreteTopology (f := fun q : ℤ × Lattice => q.1 - coord q.2)).comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))

end ChernSimons.ThreeLattice
