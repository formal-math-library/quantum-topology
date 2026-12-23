import Canon.Lemmas.HomotopyGroup.BoxLoopCollapse
import Canon.Lemmas.StableHomotopy.FibreSphereClass
import Canon.Other.Proofs.Lemmas.StableHomotopy.ThomBaseConnectivity

/-!
# The Thom space of a trivial bundle as a collapsed product

The Thom space of the trivial bundle `ℝ^{q+N}` over the orbit space `B` of `P × V_m(ℝ^{q+N})` is
the product of `B` with the collapsed cube of dimension `M = q + N`, with `B` times the base point
collapsed. So every loop of dimension less than `M` is null-homotopic, and when `B` is path
connected every class of dimension `M` is a power of the class of any fibre sphere.

## Main results

* `StiefelThom.homotopic_const_of_lt`: loops of dimension less than `q + N` are null-homotopic.
* `StiefelThom.homotopyClass_mem_zpowers`: for a path connected base the classes of dimension
  `q + N` are the powers of the class of a fibre sphere.
-/

open Matrix Topology Topology.Homotopy
open scoped unitInterval

noncomputable section

namespace StiefelThom

open Canon.LinkHomology Canon.CubeLoop

variable {Γ : Type} [Group Γ] {P : Type} [TopologicalSpace P] [MulAction Γ P] {q N m M : ℕ}
  (ρ : Γ →* orthogonalGroup (Fin m) ℝ)

/-- The pairs of a point of `P` and an orthonormal frame of `m` vectors of `ℝ^{q+N}`. -/
abbrev FramedPoint (P : Type) (q N m : ℕ) : Type :=
  P × {A : Matrix (Fin q ⊕ Fin N) (Fin m) ℝ // Aᵀ * A = 1}

/-- The point of the zero section over a pair of a point and a frame. -/
def FramedPoint.zeroDisc (x : FramedPoint P q N m) : Disc P false q N m :=
  ⟨(x.1, x.2.1, 0), x.2.2, fun h => absurd h Bool.false_ne_true, by simp⟩

/-- The relation of lying in one orbit, read on the zero section of the Thom space. -/
def orbitSetoid (P : Type) [MulAction Γ P] (q N : ℕ) : Setoid (FramedPoint P q N m) :=
  (setoid ρ P false N q).comap fun x => Sum.inl x.zeroDisc

variable {ρ}

omit [TopologicalSpace P] in
/-- Two pairs have the same orbit exactly when an element of the group takes one to the other. -/
theorem orbitSetoid_iff {x y : FramedPoint P q N m} :
    orbitSetoid ρ P q N x y ↔ ∃ γ : Γ,
      γ • x.1 = y.1 ∧ x.2.1 * (ρ γ⁻¹ : Matrix (Fin m) (Fin m) ℝ) = y.2.1 := by
  constructor
  · rintro (⟨h, -⟩ | ⟨γ, h⟩)
    · have h0 : (0 : Fin q ⊕ Fin N → ℝ) ⬝ᵥ 0 = 1 := h
      simp at h0
    · have h' := congrArg Subtype.val (Sum.inl_injective h)
      exact ⟨γ, congrArg Prod.fst h', congrArg (fun z => z.2.1) h'⟩
  · rintro ⟨γ, h₁, h₂⟩
    exact Or.inr ⟨γ, congrArg Sum.inl (Subtype.ext (Prod.ext h₁ (Prod.ext h₂ rfl)))⟩

/-- The translation of a pair by an element of the group. -/
def FramedPoint.translate (ρ : Γ →* orthogonalGroup (Fin m) ℝ) (γ : Γ)
    (x : FramedPoint P q N m) : FramedPoint P q N m :=
  ((Disc.smul ρ γ x.zeroDisc).1.1, ⟨_, (Disc.smul ρ γ x.zeroDisc).2.1⟩)

/-- The map to the orbit space is an open quotient map when the group acts continuously. -/
theorem isOpenQuotientMap_orbit (hP : ∀ γ : Γ, Continuous fun p : P => γ • p) :
    IsOpenQuotientMap
      (Quotient.mk (orbitSetoid ρ P q N) : FramedPoint P q N m → _) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  have hT : ∀ γ : Γ, Continuous
      (FramedPoint.translate ρ γ : FramedPoint P q N m → FramedPoint P q N m) := fun γ =>
    ((hP γ).comp continuous_fst).prodMk
      ((((continuous_subtype_val.comp continuous_snd).matrix_mul continuous_const)).subtype_mk _)
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
  convert isOpen_iUnion fun γ : Γ => hU.preimage (hT γ) using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨γ, h₁, h₂⟩ := orbitSetoid_iff.1 (Quotient.exact e.symm)
    have e' : FramedPoint.translate ρ γ x = y := Prod.ext h₁ (Subtype.ext h₂)
    exact ⟨γ, e'.symm ▸ hy⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨_, hγ, (Quotient.sound (orbitSetoid_iff.2 ⟨γ, rfl, rfl⟩)).symm⟩

variable (ρ)

/-- The map from pairs and points of the cube onto the orbit space times the collapsed cube. -/
def collapsePairs (P : Type) [TopologicalSpace P] [MulAction Γ P] (q N M : ℕ) :
    C(FramedPoint P q N m × (Fin M → I),
      Quotient (orbitSetoid ρ P q N) × SphereWedge M Unit) :=
  ⟨fun a => (Quotient.mk _ a.1, SphereWedge.mk () a.2),
    (continuous_quotient_mk'.comp continuous_fst).prodMk
      ((SphereWedge.continuous_mk ()).comp continuous_snd)⟩

variable [Nonempty (Fin M)]

/-- The map onto the orbit space times the collapsed cube is a quotient map. -/
theorem isQuotientMap_collapsePairs (hP : ∀ γ : Γ, Continuous fun p : P => γ • p) :
    IsQuotientMap (collapsePairs ρ P q N M) := by
  have : T2Space (SphereWedge M Unit) := SphereWedge.t2Space
  have hsurj : Function.Surjective (SphereWedge.mk () : (Fin M → I) → SphereWedge M Unit) :=
    fun z => by
      rcases SphereWedge.exists_mk_or_eq_base z with rfl | ⟨_, p, rfl⟩
      · exact ⟨fun _ => 0, SphereWedge.mk_eq_base ⟨Classical.arbitrary _, Or.inl rfl⟩⟩
      · exact ⟨p, rfl⟩
  have h₁ := ((isOpenQuotientMap_orbit (ρ := ρ) (q := q) (N := N) hP).prodMap
    (IsOpenQuotientMap.id (X := Fin M → I))).isQuotientMap
  have h₂ : IsProperMap (Prod.map (id : Quotient (orbitSetoid ρ P q N) → _)
      (SphereWedge.mk () : (Fin M → I) → SphereWedge M Unit)) :=
    isProperMap_id.prodMap (SphereWedge.continuous_mk ()).isProperMap
  exact (h₂.isClosedMap.isQuotientMap h₂.continuous
    (Function.surjective_id.prodMap hsurj)).comp h₁

variable {ρ}

/-- The point of the disc bundle over a pair given by a point of the cube. -/
def pairDisc (h : q + N = M) (a : FramedPoint P q N m × (Fin M → I)) : Disc P false q N m :=
  ⟨(a.1.1, a.1.2.1, cubeVector h a.2), a.1.2.2, fun hc => absurd hc Bool.false_ne_true,
    cubeVector_dotProduct_le h a.2⟩

omit [MulAction Γ P] [Nonempty (Fin M)] in
/-- The points of the disc bundle given by the points of the cube depend continuously on them. -/
theorem continuous_pairDisc (h : q + N = M) :
    Continuous (pairDisc h : FramedPoint P q N m × (Fin M → I) → _) :=
  ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_cubeVector h).comp continuous_snd))).subtype_mk _

omit [TopologicalSpace P] [MulAction Γ P] [Nonempty (Fin M)] in
/-- The vector of a point of the cube has length one exactly on the boundary. -/
theorem cubeVector_dotProduct_eq_one_iff (h : q + N = M) (u : Fin M → I) :
    cubeVector h u ⬝ᵥ cubeVector h u = 1 ↔ u ∈ Cube.boundary (Fin M) := by
  rw [cubeVector_dotProduct]
  exact Disc.ofCube_dotProduct_eq_one_iff () false M u

omit [TopologicalSpace P] [MulAction Γ P] [Nonempty (Fin M)] in
/-- Two points of the cube with the same vector are equal or both on the boundary. -/
theorem eq_of_cubeVector_eq (h : q + N = M) {u u' : Fin M → I}
    (e : cubeVector h u = cubeVector h u') :
    (u ∈ Cube.boundary (Fin M) ∧ u' ∈ Cube.boundary (Fin M)) ∨ u = u' := by
  refine Disc.eq_of_ofCube_vector_eq () () false M u u' (funext fun j => ?_)
  rcases j with j | j
  · simpa [cubeVector] using congrFun e (finSumFinEquiv.symm (Fin.cast h.symm j))
  · exact j.elim0

omit [TopologicalSpace P] [MulAction Γ P] [Nonempty (Fin M)] in
/-- Every vector of the unit ball is the vector of a point of the cube. -/
theorem exists_cubeVector_eq (h : q + N = M) (v : Fin q ⊕ Fin N → ℝ) (hv : v ⬝ᵥ v ≤ 1) :
    ∃ u, cubeVector h u = v := by
  let e := (finSumFinEquiv.trans (finCongr h)).trans (Equiv.sumEmpty (Fin M) (Fin 0)).symm
  obtain ⟨u, hu⟩ := Disc.exists_ofCube_vector_eq () false M (v ∘ e.symm)
    ((comp_equiv_dotProduct_comp_equiv v v e.symm).trans_le hv)
  exact ⟨u, funext fun r => (congrFun hu (e r)).trans (congrArg v (e.symm_apply_apply r))⟩

omit [MulAction Γ P] [Nonempty (Fin M)] in
/-- The points of the disc bundle given by the points of the cube exhaust it topologically. -/
theorem isQuotientMap_pairDisc (h : q + N = M) :
    IsQuotientMap (pairDisc h : FramedPoint P q N m × (Fin M → I) → _) := by
  let V := {v : Fin q ⊕ Fin N → ℝ // v ⬝ᵥ v ≤ 1}
  let g : (Fin M → I) → V := fun u => ⟨cubeVector h u, cubeVector_dotProduct_le h u⟩
  have hg : IsProperMap g := ((continuous_cubeVector h).subtype_mk _).isProperMap
  have hgs : Function.Surjective g := fun v => by
    obtain ⟨u, hu⟩ := exists_cubeVector_eq h v.1 v.2
    exact ⟨u, Subtype.ext hu⟩
  let E : FramedPoint P q N m × V ≃ₜ Disc P false q N m :=
    { toFun := fun a => ⟨(a.1.1, a.1.2.1, a.2.1), a.1.2.2,
        fun hc => absurd hc Bool.false_ne_true, a.2.2⟩
      invFun := fun x => ((x.1.1, ⟨x.1.2.1, x.2.1⟩), ⟨x.1.2.2, x.2.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        (((continuous_fst.comp continuous_snd).comp continuous_subtype_val).subtype_mk _)).prodMk
          (((continuous_snd.comp continuous_snd).comp continuous_subtype_val).subtype_mk _) }
  have hp := isProperMap_id (X := FramedPoint P q N m) |>.prodMap hg
  exact E.isQuotientMap.comp
    (hp.isClosedMap.isQuotientMap hp.continuous (Function.surjective_id.prodMap hgs))

variable (ρ)

/-- The class in the Thom space of the point given by a pair and a point of the cube. -/
def trivialCollapsePoint (h : q + N = M) (a : FramedPoint P q N m × (Fin M → I)) :
    Space ρ P false N q :=
  Space.mk ρ (pairDisc h a)

/-- The classes of the points given by pairs and points of the cube present the Thom space, when
the base is not empty. -/
theorem isQuotientMap_trivialCollapsePoint [Nonempty (FramedPoint P q N m)] (h : q + N = M) :
    IsQuotientMap (trivialCollapsePoint ρ h : FramedPoint P q N m × (Fin M → I) → _) := by
  refine IsQuotientMap.comp (g := Space.mk ρ) ?_ (isQuotientMap_pairDisc h)
  refine isQuotientMap_iff_isClosed.2 ⟨fun z => ?_, fun s => ⟨fun hs => hs.preimage
    (continuous_quotient_mk'.comp continuous_inl), fun hs => ?_⟩⟩
  · rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
    · exact ⟨x, rfl⟩
    · exact ⟨pairDisc h (Classical.arbitrary (FramedPoint P q N m), fun _ => 0),
        Space.mk_eq_base ((cubeVector_dotProduct_eq_one_iff h _).2
          ⟨Classical.arbitrary _, Or.inl rfl⟩)⟩
  · exact isQuotientMap_quotient_mk'.isClosed_preimage.1
      (isClosed_sum_iff.2 ⟨hs, isClosed_discrete _⟩)

omit [Nonempty (Fin M)] in
/-- The class of a point given by a pair and a point of the cube depends only on its image in the
orbit space times the collapsed cube. -/
theorem factorsThrough_trivialCollapsePoint (h : q + N = M) :
    Function.FactorsThrough (trivialCollapsePoint ρ h) (collapsePairs ρ P q N M) := by
  rintro ⟨x, u⟩ ⟨x', u'⟩ e
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  by_cases hu : SphereWedge.mk () u = (SphereWedge.base : SphereWedge M Unit)
  · exact (Space.mk_eq_base ((cubeVector_dotProduct_eq_one_iff h u).2
      (SphereWedge.mk_eq_base_iff.1 hu))).trans (Space.mk_eq_base
        ((cubeVector_dotProduct_eq_one_iff h u').2
          (SphereWedge.mk_eq_base_iff.1 (e₂ ▸ hu)))).symm
  · obtain rfl := (SphereWedge.eq_of_mk_eq e₂ hu).2
    obtain ⟨γ, h₁, h₂⟩ := orbitSetoid_iff.1 (Quotient.exact e₁)
    exact (Space.mk_smul γ _).symm.trans (congrArg (Space.mk ρ)
      (Subtype.ext (Prod.ext h₁ (Prod.ext h₂ rfl))))

/-- The map of the orbit space times the collapsed cube onto the Thom space. -/
def trivialCollapse (hP : ∀ γ : Γ, Continuous fun p : P => γ • p) (h : q + N = M) :
    C(Quotient (orbitSetoid ρ P q N) × SphereWedge M Unit, Space ρ P false N q) :=
  (isQuotientMap_collapsePairs ρ hP).lift
    ⟨trivialCollapsePoint ρ h, continuous_quotient_mk'.comp
      (continuous_inl.comp (continuous_pairDisc h))⟩
    (factorsThrough_trivialCollapsePoint ρ h)

/-- The value of the collapse at the images of a pair and of a point of the cube. -/
theorem trivialCollapse_mk (hP : ∀ γ : Γ, Continuous fun p : P => γ • p) (h : q + N = M)
    (x : FramedPoint P q N m) (u : Fin M → I) :
    trivialCollapse ρ hP h (Quotient.mk _ x, SphereWedge.mk () u) =
      Space.mk ρ (pairDisc h (x, u)) :=
  ContinuousMap.congr_fun ((isQuotientMap_collapsePairs ρ hP).lift_comp
    ⟨trivialCollapsePoint ρ h, continuous_quotient_mk'.comp
      (continuous_inl.comp (continuous_pairDisc h))⟩
    (factorsThrough_trivialCollapsePoint ρ h)) (x, u)

/-- The Thom space is the orbit space times the collapsed cube, with the orbit space times the
base point collapsed. -/
theorem isBaseCollapse_trivialCollapse (hP : ∀ γ : Γ, Continuous fun p : P => γ • p)
    (h : q + N = M) [Nonempty (FramedPoint P q N m)] :
    IsBaseCollapse (trivialCollapse ρ hP h) (Space.base ρ) := by
  refine ⟨?_, fun b => ?_, fun a c e => ?_⟩
  · refine IsQuotientMap.of_comp (isQuotientMap_collapsePairs ρ hP).continuous
      (trivialCollapse ρ hP h).continuous ?_
    exact (funext fun a => trivialCollapse_mk ρ hP h a.1 a.2 :
      trivialCollapse ρ hP h ∘ collapsePairs ρ P q N M = trivialCollapsePoint ρ h) ▸
        isQuotientMap_trivialCollapsePoint ρ h
  · induction b using Quotient.inductionOn with
    | _ x =>
      have hb : (fun _ => 0 : Fin M → I) ∈ Cube.boundary (Fin M) :=
        ⟨Classical.arbitrary _, Or.inl rfl⟩
      rw [← SphereWedge.mk_eq_base (x := ()) hb, trivialCollapse_mk]
      exact Space.mk_eq_base ((cubeVector_dotProduct_eq_one_iff h _).2 hb)
  · obtain ⟨⟨x, u⟩, rfl⟩ := (isQuotientMap_collapsePairs ρ hP).surjective a
    obtain ⟨⟨x', u'⟩, rfl⟩ := (isQuotientMap_collapsePairs ρ hP).surjective c
    change trivialCollapse ρ hP h (Quotient.mk _ x, SphereWedge.mk () u) =
      trivialCollapse ρ hP h (Quotient.mk _ x', SphereWedge.mk () u') at e
    rw [trivialCollapse_mk, trivialCollapse_mk] at e
    rcases Quotient.exact e with ⟨hu, hu'⟩ | ⟨γ, hγ⟩
    · have hb := SphereWedge.mk_eq_base (x := ()) ((cubeVector_dotProduct_eq_one_iff h u).1 hu)
      have hb' := SphereWedge.mk_eq_base (x := ())
        ((cubeVector_dotProduct_eq_one_iff h u').1 hu')
      exact ⟨hb.trans hb'.symm, fun hne => absurd hb hne⟩
    · have hγ' := congrArg Subtype.val (Sum.inl_injective hγ)
      refine ⟨?_, fun _ => Quotient.sound (orbitSetoid_iff.2
        ⟨γ, congrArg Prod.fst hγ', congrArg (fun z => z.2.1) hγ'⟩)⟩
      rcases eq_of_cubeVector_eq h (congrArg (fun z => z.2.2) hγ') with ⟨hu, hu'⟩ | rfl
      · exact (SphereWedge.mk_eq_base (x := ()) hu).trans (SphereWedge.mk_eq_base hu').symm
      · rfl

/-- The loops of the Thom space of dimension less than `q + N` are null-homotopic. -/
theorem homotopic_const_of_lt (hP : ∀ γ : Γ, Continuous fun p : P => γ • p) {k : ℕ}
    (hk : k < q + N)
    (f : GenLoop (Fin k) ((spectrum ρ P false N).space q) ((spectrum ρ P false N).base q)) :
    GenLoop.Homotopic f GenLoop.const := by
  have : Nonempty (Fin (q + N)) := ⟨⟨0, by omega⟩⟩
  rcases isEmpty_or_nonempty (FramedPoint P q N m) with hB | hB
  · have hsub : ∀ z : Space ρ P false N q, z = Space.base ρ := fun z => by
      rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
      · exact hB.elim (x.1.1, ⟨x.1.2.1, x.2.1⟩)
      · rfl
    rw [show f = GenLoop.const from GenLoop.ext _ _ fun u => hsub (f u)]
  · exact (isBaseCollapse_trivialCollapse ρ hP rfl).homotopic_const_of_lt hk f

omit [Nonempty (Fin M)] in
/-- The image under a map of a power of a class is a power of the image of the class. -/
theorem homotopyClass_map_mem_zpowers {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty (Fin M)] (f : C(X, Y)) {x : X} {ℓ g : Ω^ (Fin M) X x}
    (h : GenLoop.homotopyClass g ∈ Subgroup.zpowers (GenLoop.homotopyClass ℓ)) :
    GenLoop.homotopyClass (GenLoop.map f g) ∈
      Subgroup.zpowers (GenLoop.homotopyClass (GenLoop.map f ℓ)) := by
  let φ : HomotopyGroup (Fin M) X x →* HomotopyGroup (Fin M) Y (f x) :=
    { toFun := Quotient.map (GenLoop.map f) fun _ _ e => GenLoop.Homotopic.map f e
      map_one' := congrArg Quotient.mk' (GenLoop.map_const f)
      map_mul' := by
        rintro ⟨a⟩ ⟨b⟩
        have i : Fin M := Classical.arbitrary _
        refine ((congrArg (Quotient.map (GenLoop.map f) fun _ _ e => GenLoop.Homotopic.map f e)
          (HomotopyGroup.mul_spec (i := i))).trans (congrArg Quotient.mk' ?_)).trans
            (HomotopyGroup.mul_spec (i := i)).symm
        exact GenLoop.ext _ _ fun y => apply_ite f _ _ _ }
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 h
  exact Subgroup.mem_zpowers_iff.2 ⟨z, (map_zpow φ _ z).symm.trans (congrArg φ hz)⟩

/-- Over a path connected base every class of dimension `q + N` of the Thom space is a power of
the class of any fibre sphere. -/
theorem homotopyClass_mem_zpowers (hP : ∀ γ : Γ, Continuous fun p : P => γ • p) (h : q + N = M)
    [PathConnectedSpace (Quotient (orbitSetoid ρ P q N))]
    {δ : GenLoop (Fin M) ((spectrum ρ P false N).space q) ((spectrum ρ P false N).base q)}
    (hδ : IsFibreSphere δ)
    (f : GenLoop (Fin M) ((spectrum ρ P false N).space q) ((spectrum ρ P false N).base q)) :
    GenLoop.homotopyClass f ∈ Subgroup.zpowers (GenLoop.homotopyClass δ) := by
  have hM : 0 < M := Fin.pos_iff_nonempty.2 inferInstance
  have : T2Space (SphereWedge M Unit) := SphereWedge.t2Space
  obtain ⟨x₀⟩ : Nonempty (Quotient (orbitSetoid ρ P q N)) := inferInstance
  induction x₀ using Quotient.inductionOn with
  | _ x₀ =>
    have : Nonempty (FramedPoint P q N m) := ⟨x₀⟩
    have hπ := isBaseCollapse_trivialCollapse ρ hP h
    let c : GenLoop (Fin M) ((spectrum ρ P false N).space q) ((spectrum ρ P false N).base q) :=
      ⟨⟨fun u => Space.mk ρ (pairDisc h (x₀, u)), continuous_quotient_mk'.comp
          (continuous_inl.comp ((continuous_pairDisc h).comp
            (continuous_const.prodMk continuous_id)))⟩,
        fun u hu => Space.mk_eq_base (cubeVector_dotProduct_of_mem_boundary h hu)⟩
    have hc : ∀ f', GenLoop.homotopyClass f' ∈ Subgroup.zpowers (GenLoop.homotopyClass c) := by
      intro f'
      obtain ⟨g, hg⟩ := hπ.exists_homotopic_fibreLoop (Quotient.mk _ x₀) f'
      let π₀ : C(SphereWedge M Unit, Space ρ P false N q) :=
        (trivialCollapse ρ hP h).comp ((ContinuousMap.const _ (Quotient.mk _ x₀)).prodMk
          (ContinuousMap.id _))
      have hl := GenLoop.homotopyClass_mem_zpowers_of_collapse (identityLoop M)
        (fun z => by
          rcases SphereWedge.exists_mk_or_eq_base z with rfl | ⟨_, p, rfl⟩
          · exact ⟨fun _ => 0, SphereWedge.mk_eq_base ⟨⟨0, hM⟩, Or.inl rfl⟩⟩
          · exact ⟨p, rfl⟩)
        (fun u u' e => by
          by_cases hu : SphereWedge.mk () u = (SphereWedge.base : SphereWedge M Unit)
          · exact Or.inl ⟨SphereWedge.mk_eq_base_iff.1 hu,
              SphereWedge.mk_eq_base_iff.1 (e.symm.trans hu)⟩
          · exact Or.inr (SphereWedge.eq_of_mk_eq e hu).2) g
      have hb : π₀ SphereWedge.base = Space.base ρ := hπ.apply_base _
      have key : ∀ {y : Space ρ P false N q} (hy : π₀ SphereWedge.base = y)
          (a b : GenLoop (Fin M) (Space ρ P false N q) y),
          (∀ u, a u = π₀ (g u)) → (∀ u, b u = π₀ (identityLoop M u)) →
          GenLoop.homotopyClass a ∈ Subgroup.zpowers (GenLoop.homotopyClass b) := by
        rintro _ rfl a b ha hb'
        rw [show a = GenLoop.map π₀ g from GenLoop.ext _ _ ha,
          show b = GenLoop.map π₀ (identityLoop M) from GenLoop.ext _ _ hb']
        exact homotopyClass_map_mem_zpowers π₀ hl
      refine (congrArg (· ∈ Subgroup.zpowers (GenLoop.homotopyClass c))
        (GenLoop.homotopyClass_eq_iff.2 hg)).mpr ?_
      exact key hb _ c (fun _ => rfl) fun u => (trivialCollapse_mk ρ hP h x₀ u).symm
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 (hc δ)
    have hcs : IsFibreSphere c :=
      ⟨(finSumFinEquiv.trans (finCongr h)).trans (Equiv.sumEmpty (Fin M) (Fin 0)).symm,
        fun u => ⟨pairDisc h (x₀, u), rfl, rfl⟩⟩
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.1 (GenLoop.homotopyClass_mem_zpowers_of_collapse
      (foldLoop δ) (hδ.surjective_foldLoop hM) hδ.eq_of_foldLoop_eq (foldLoop c))
    have hab : a * b = 1 := by
      refine GenLoop.injective_zpow_homotopyClass_of_collapse (foldLoop c)
        (hcs.surjective_foldLoop hM) hcs.eq_of_foldLoop_eq ?_
      have ha' : GenLoop.homotopyClass (foldLoop c) ^ a = GenLoop.homotopyClass (foldLoop δ) :=
        ((map_zpow (foldHom (ρ := ρ) (P := P) (c := false) (n := N) (q := q) (N := M))
          (GenLoop.homotopyClass c) a).symm.trans (congrArg foldHom ha) :)
      change GenLoop.homotopyClass (foldLoop c) ^ (a * b) =
        GenLoop.homotopyClass (foldLoop c) ^ (1 : ℤ)
      rw [_root_.zpow_mul, ha', hb, zpow_one]
    have hcδ : GenLoop.homotopyClass c ∈ Subgroup.zpowers (GenLoop.homotopyClass δ) := by
      refine Subgroup.mem_zpowers_iff.2 ⟨b, ?_⟩
      rw [← ha, ← _root_.zpow_mul, hab, zpow_one]
    exact (Subgroup.zpowers_le.2 hcδ) (hc f)

end StiefelThom
