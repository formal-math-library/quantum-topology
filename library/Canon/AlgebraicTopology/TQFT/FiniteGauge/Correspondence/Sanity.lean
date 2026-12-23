import Canon.AlgebraicTopology.TQFT.FiniteGauge.Correspondence
import Canon.Geometry.Manifold.Bordism.OneDimensional
import Canon.AlgebraicTopology.TQFT.Extended.Family.Sum.Sanity
import Canon.Lemmas.InfinityCat.SingularKan
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section

section FiniteGroupoids

open CategoryTheory TensorProduct MulOpposite

namespace CorrespondenceSanity

/-- The codiscrete groupoid on `ℕ` (one isomorphism between any two objects). -/
instance : Groupoid (Codiscrete ℕ) :=
  Groupoid.ofIsIso fun _ => ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Infinitely many objects, all isomorphic, trivial automorphisms: a finite groupoid.
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
theorem isEssentiallyFinite_codiscrete : Groupoid.IsEssentiallyFinite (Codiscrete ℕ) := by
  have : Subsingleton (_root_.Quotient (isIsomorphicSetoid (Codiscrete ℕ))) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound ⟨default⟩⟩
  exact ⟨inferInstance, fun _ => inferInstance⟩

/-- The discrete groupoid on `ℕ` has infinitely many isomorphism classes: not finite.
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
theorem not_isEssentiallyFinite_discrete : ¬ Groupoid.IsEssentiallyFinite (Discrete ℕ) := by
  intro h
  have := h.finite_isoClasses
  have : Finite ℕ := Finite.of_injective
    (fun n : ℕ => (⟦⟨n⟩⟧ : _root_.Quotient (isIsomorphicSetoid (Discrete ℕ)))) fun a b hab => by
      obtain ⟨i⟩ := Quotient.exact hab
      exact Discrete.eq_of_hom i.hom
  exact not_finite ℕ

/-- The point as an object of `Fam_n`. -/
abbrev ptObj : Groupoid.FamCell.{0, 0} (Discrete PUnit.{1}) := ⟨Discrete PUnit.{1}, 𝟭 _⟩

/-- `BG` for `G = ℤ/2` as an object of `Fam_n`. -/
abbrev bgObj : Groupoid.FamCell.{0, 0} (Discrete PUnit.{1}) :=
  ⟨SingleObj (Multiplicative (ZMod 2)), (Functor.const _).obj ⟨⟨⟩⟩⟩

/-- The 1-cell `pt ← pt → BG`. -/
abbrev ptToBG : Groupoid.FamCell.{0, 0} (Comma ptObj.toBase bgObj.toBase) :=
  ⟨Discrete PUnit.{1}, (Functor.const _).obj ⟨⟨⟨⟩⟩, SingleObj.star (Multiplicative (ZMod 2)), 𝟙 _⟩⟩

/-- The 1-cell `BG ← pt → pt`. -/
abbrev bgToPt : Groupoid.FamCell.{0, 0} (Comma bgObj.toBase ptObj.toBase) :=
  ⟨Discrete PUnit.{1}, (Functor.const _).obj ⟨SingleObj.star (Multiplicative (ZMod 2)), ⟨⟨⟩⟩, 𝟙 _⟩⟩

/-- The composite `pt → BG → pt` is the homotopy fibre product `pt ×^h_{BG} pt ≃ G`: its objects
`(1)` and `(g)`, `g ≠ 1`, are not isomorphic (the strict fibre product is a point).
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
theorem comp_pt_bg_pt_not_iso :
    ∃ x y : (Groupoid.FamCell.comp ptToBG bgToPt).apex, IsEmpty (x ≅ y) := by
  refine ⟨⟨Discrete.mk PUnit.unit, Discrete.mk PUnit.unit, (1 : Multiplicative (ZMod 2))⟩,
    ⟨Discrete.mk PUnit.unit, Discrete.mk PUnit.unit, Multiplicative.ofAdd (1 : ZMod 2)⟩,
    ⟨fun i => ?_⟩⟩
  have h := i.hom.w
  simp only [Functor.comp_map, Functor.const_obj_map] at h
  exact absurd (congrArg Multiplicative.toAdd h) (by decide)

/-- The point over `b` in `Discrete Bool`. -/
abbrev ptOver (b : Bool) : Groupoid.FamCell.{0, 0} (Discrete Bool) :=
  ⟨Discrete PUnit.{1}, (Functor.const _).obj ⟨b⟩⟩

/-- Same apex, non-isomorphic legs: the point over `true` and the point over `false` in
`Discrete Bool` are not equivalent cells. Catches an `Equivalent` that drops the compatibility
with the maps to the boundary.
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
theorem not_equivalent_ptOver_true_false : ¬ (ptOver true).Equivalent (ptOver false) := by
  rintro ⟨e, ⟨i⟩⟩
  exact Bool.false_ne_true (Discrete.eq_of_hom (i.hom.app ⟨⟨⟩⟩))

/-- The apex of a cell is a groupoid, not only a category: two of its objects joined by an arrow
are isomorphic, so that its components, over which the source sums, are its isomorphism classes.
Catches a cell that is a category over a category: the ordered set `0 ≤ 1` over the point has
an arrow between two objects that are not isomorphic.
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
theorem famCell_nonempty_iso_of_hom :
    ∀ {B : Type} [Groupoid.{0} B] (a : Groupoid.FamCell.{0, 0} B) {x y : a.apex},
      (x ⟶ y) → Nonempty (x ≅ y) :=
  @fun _ _ _ x y m => ⟨(Groupoid.isoEquivHom x y).symm m⟩

/-- The codiscrete groupoid on `ℕ` as an object of `Fam_n`. -/
abbrev codiscreteObj : Groupoid.FamCell.{0, 0} (Discrete PUnit.{1}) :=
  ⟨Codiscrete ℕ, (Functor.const _).obj ⟨⟨⟩⟩⟩

/-- The point is essentially finite. -/
theorem isEssentiallyFinite_pt : Groupoid.IsEssentiallyFinite (Discrete PUnit.{1}) :=
  ⟨inferInstance, fun _ => inferInstance⟩

/-- `Fam 0` identifies equivalent groupoids: the codiscrete groupoid on `ℕ` (infinitely many
objects, all uniquely isomorphic) and the point have the same class.
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
theorem fam_zero_codiscrete_eq_pt :
    (Quot.mk _ ⟨codiscreteObj, isEssentiallyFinite_codiscrete⟩ : Groupoid.Fam.{0, 0} 0) =
      Quot.mk _ ⟨ptObj, isEssentiallyFinite_pt⟩ := by
  let e : Codiscrete ℕ ≌ Discrete PUnit.{1} :=
    CategoryTheory.Equivalence.mk (Functor.star _) ((Functor.const _).obj ⟨0⟩)
      (NatIso.ofComponents (fun _ => default) fun _ => Subsingleton.elim _ _)
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _)
  exact Quot.sound ⟨e, ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _⟩⟩

/-- The tensor unit is a left unit at `BG`: `pt × BG ≃ BG` over the point. Catches a unit that is
not the point (the empty groupoid gives the empty product) and a `tensorObj` dropping its second
argument.
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
theorem tensorObj_unit_bgObj_equivalent :
    (Groupoid.FamCell.tensorObj Groupoid.FamCell.unit bgObj).Equivalent bgObj :=
  ⟨prod.leftUnitorEquivalence _,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _⟩⟩

/-- `BG × BG` is not equivalent to `BG` for `G = ℤ/2`: the automorphism group of the object has
order 4 against 2. Catches a `tensorObj` that drops one of its arguments.
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
theorem not_tensorObj_bgObj_bgObj_equivalent :
    ¬ (Groupoid.FamCell.tensorObj bgObj bgObj).Equivalent bgObj := by
  rintro ⟨e, -⟩
  let x : (Groupoid.FamCell.tensorObj bgObj bgObj).apex :=
    (SingleObj.star (Multiplicative (ZMod 2)), SingleObj.star (Multiplicative (ZMod 2)))
  have h := Nat.card_congr (e.fullyFaithfulFunctor.homEquiv (X := x) (Y := x))
  change Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) =
    Nat.card (Multiplicative (ZMod 2)) at h
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at h
  exact absurd h (by decide)

/-- The apex of `id BG ∘ (BG ← pt → pt)`. -/
abbrev idCompApex : Type := (Groupoid.FamCell.comp (Groupoid.FamCell.id bgObj) bgToPt).apex

/-- Parallel arrows of `idCompApex` are equal (the comma square determines them). -/
instance (X Y : idCompApex) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => Comma.hom_ext _ _ ((cancel_mono Y.hom).mp
    (f.w.trans (by rw [Subsingleton.elim f.right g.right]; exact g.w.symm)))
    (Subsingleton.elim _ _)⟩

/-- The object `(∗, ∗, 1)` of `idCompApex`. -/
abbrev idCompBase : idCompApex := ⟨SingleObj.star _, ⟨⟨⟩⟩, 𝟙 _⟩

/-- The identity cell is a left unit: `id BG ∘ (BG ← pt → pt)` is equivalent to `BG ← pt → pt`
(the homotopy fibre product `BG ×^h_{BG} pt` is contractible). Catches an identity cell that is
not the diagonal (a collapsed apex gives `pt ×^h_{BG} pt ≃ G`, two components).
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
theorem comp_id_bgToPt_equivalent :
    (Groupoid.FamCell.comp (Groupoid.FamCell.id bgObj) bgToPt).Equivalent bgToPt := by
  refine ⟨CategoryTheory.Equivalence.mk (Functor.star _) ((Functor.const _).obj idCompBase)
    (NatIso.ofComponents (fun X : idCompApex =>
      Comma.isoMk (@asIso _ _ _ _ X.hom (IsIso.of_groupoid _)) (Iso.refl _) rfl)
      fun _ => Subsingleton.elim _ _)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _),
    ⟨NatIso.ofComponents (fun X : idCompApex =>
      Comma.isoMk (@asIso _ _ _ _ X.hom (IsIso.of_groupoid _)).symm (Iso.refl _)
        (Subsingleton.elim _ _))
      fun {X Y} m => Comma.hom_ext _ _ ?_ (Subsingleton.elim _ _)⟩⟩
  have hw := m.w
  change m.left ≫ Y.hom = X.hom ≫ 𝟙 _ at hw
  simp only [Comma.comp_left, Comma.isoMk_hom_left, Iso.symm_hom, asIso_inv]
  refine (Category.id_comp _).trans ((cancel_epi X.hom).mp ?_)
  rw [IsIso.hom_inv_id_assoc, IsIso.comp_inv_eq]
  exact (hw.trans (Category.comp_id _)).symm

/-- `BG` for `G = ℤ/2` is a finite groupoid (one isomorphism class, automorphism group `ℤ/2`):
the source's basic example of an object of `Fam_n`, the classifying groupoid of a finite group.
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
theorem isEssentiallyFinite_bgZModTwo :
    Groupoid.IsEssentiallyFinite (SingleObj (Multiplicative (ZMod 2))) :=
  ⟨Finite.of_surjective _ Quotient.mk_surjective (α := Unit),
    fun _ => show Finite (Multiplicative (ZMod 2)) from inferInstance⟩

/-- The correspondence `BG ← BG → pt` for `G = ℤ/2` as a 1-cell of `Fam_n` from `BG` to `pt`:
apex `BG`, the identity leg to `BG` and the unique leg to the point, over the homotopy fibre
product `Comma bgObj.toBase ptObj.toBase`.
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
def bgCorrPt : Groupoid.FamCell.{0, 0} (Comma bgObj.toBase ptObj.toBase) :=
  ⟨SingleObj (Multiplicative (ZMod 2)),
    { obj := fun _ => (⟨SingleObj.star (Multiplicative (ZMod 2)), ⟨⟨⟩⟩, 𝟙 _⟩ :
        Comma bgObj.toBase ptObj.toBase)
      map := fun g => { left := g, right := 𝟙 _, w := Subsingleton.elim _ _ }
      map_id := fun _ => Comma.hom_ext _ _ rfl rfl
      map_comp := fun _ _ => Comma.hom_ext _ _ rfl rfl }⟩

/-- The point with its finiteness, as an object of `Fam_n`. -/
abbrev ptFin :
    {X : Groupoid.FamCell.{0, 0} (Discrete PUnit.{1}) // Groupoid.IsEssentiallyFinite X.apex} :=
  ⟨ptObj, isEssentiallyFinite_pt⟩

/-- The empty groupoid is essentially finite. -/
theorem isEssentiallyFinite_empty : Groupoid.IsEssentiallyFinite (Discrete PEmpty.{1}) :=
  ⟨Finite.of_surjective (α := PEmpty.{1}) PEmpty.elim
    fun c => Quotient.inductionOn c fun x => x.as.elim, fun x => x.as.elim⟩

/-- The 1-cell `pt ← C → pt` with apex `C`. -/
abbrev span (C : Type) [Groupoid.{0} C] :
    Groupoid.FamCell.{0, 0} (Comma ptObj.toBase ptObj.toBase) :=
  ⟨C, (Functor.const _).obj ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, 𝟙 _⟩⟩

/-- `Nonempty apex` is invariant under `Equivalent`. -/
theorem nonempty_iff_of_equivalent {B : Type} [Groupoid.{0} B] {a b : Groupoid.FamCell.{0, 0} B}
    (h : a.Equivalent b) : Nonempty a.apex ↔ Nonempty b.apex := by
  obtain ⟨e, -⟩ := h
  exact ⟨fun ⟨x⟩ => ⟨e.functor.obj x⟩, fun ⟨y⟩ => ⟨e.inverse.obj y⟩⟩

/-- In `Fam 1` the 1-cells `pt ← ∅ → pt` and `pt ← pt → pt` are different: the class of a 1-cell
in `FamCells 0` over `Comma pt pt` remembers whether its apex is empty. Catches a `FamCells 0`
that does not keep the cell (a collapsed quotient) and a `Fam (n+1)` forgetting its top cell.
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
theorem fam_one_empty_ne_pt :
    (⟨ptFin, ptFin, Quot.mk _ ⟨span (Discrete PEmpty.{1}), isEssentiallyFinite_empty⟩⟩ :
        Groupoid.Fam.{0, 0} 1) ≠
      ⟨ptFin, ptFin, Quot.mk _ ⟨span (Discrete PUnit.{1}), isEssentiallyFinite_pt⟩⟩ := by
  intro h
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
  have h3 := congrArg (Quot.lift (fun a : {a : Groupoid.FamCell.{0, 0}
      (Comma ptObj.toBase ptObj.toBase) // Groupoid.IsEssentiallyFinite a.apex} =>
        Nonempty a.1.apex)
    (fun _ _ hab => propext (nonempty_iff_of_equivalent hab))) h2
  exact (show ¬ Nonempty (Discrete PEmpty.{1}) from fun ⟨⟨x⟩⟩ => x.elim)
    (h3.mpr ⟨⟨PUnit.unit⟩⟩)

/-- The 1-cell `pt ← pt → pt` with its finiteness. -/
abbrev spanPtFin : {a : Groupoid.FamCell.{0, 0} (Comma ptObj.toBase ptObj.toBase) //
    Groupoid.IsEssentiallyFinite a.apex} :=
  ⟨span (Discrete PUnit.{1}), isEssentiallyFinite_pt⟩

/-- The object of the boundary `Comma a.toBase b.toBase` of a 2-cell between `a = b = pt ← pt → pt`. -/
abbrev spanPtBase : Comma spanPtFin.1.toBase spanPtFin.1.toBase := ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, 𝟙 _⟩

/-- The 2-cell with apex `C` over the single object of the boundary. -/
abbrev cell₂ (C : Type) [Groupoid.{0} C] :
    Groupoid.FamCell.{0, 0} (Comma spanPtFin.1.toBase spanPtFin.1.toBase) :=
  ⟨C, (Functor.const _).obj spanPtBase⟩

/-- `Fam 2` identifies equivalent 2-cells: between the 1-cells `pt ← pt → pt` and
`pt ← pt → pt`, the 2-cells with apex the codiscrete groupoid on `ℕ` and with apex the point, over
`Comma a.toBase b.toBase`, are equal. Catches a `FamCells (m+1)` or a
`FamCells 0` that takes top cells up to isomorphism or equality instead of equivalence.
Catalogue: qt-def-the-n-category-fam-n-of-finite-groupoids-and-correspondences. -/
theorem fam_two_codiscrete_eq_pt :
    (⟨ptFin, ptFin, ⟨spanPtFin, spanPtFin,
        Quot.mk _ ⟨cell₂ (Codiscrete ℕ), isEssentiallyFinite_codiscrete⟩⟩⟩ :
        Groupoid.Fam.{0, 0} 2) =
      ⟨ptFin, ptFin, ⟨spanPtFin, spanPtFin,
        Quot.mk _ ⟨cell₂ (Discrete PUnit.{1}), isEssentiallyFinite_pt⟩⟩⟩ := by
  let e : Codiscrete ℕ ≌ Discrete PUnit.{1} :=
    CategoryTheory.Equivalence.mk (Functor.star _) ((Functor.const _).obj ⟨0⟩)
      (NatIso.ofComponents (fun _ => default) fun _ => Subsingleton.elim _ _)
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _)
  refine congrArg (fun c => (⟨ptFin, ptFin, ⟨spanPtFin, spanPtFin, c⟩⟩ :
    Groupoid.Fam.{0, 0} 2)) (Quot.sound ⟨e, ⟨NatIso.ofComponents (fun _ => Iso.refl _) ?_⟩⟩)
  intro _ _ _
  rfl

section BunG

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {n : ℕ}
  {Y₀ Y₁ : ClosedOrientedManifold.{0} n}

/-- The incoming leg of `Bun_G(W)` restricts along the incoming boundary: the point `p` of `P`
lies over `y ∈ Y₀` in the restriction iff it lies over `inclIn y` in `W`.
Catalogue: qt-con-bung-functor-of-g-bundle-groupoids. -/
theorem cobordism_bunG_fst_proj (W : ClosedOrientedManifold.Cobordism Y₀ Y₁)
    (P : PrincipalBundle.Bun G W.W) (p : P.of.proj ⁻¹' Set.range W.inclIn) (y : Y₀) :
    ((W.bunG G).toBase.obj P).left.of.proj p = y ↔ P.of.proj p = W.inclIn y := by
  change W.isSmoothEmbedding_inclIn.isEmbedding.toHomeomorph.symm _ = y ↔ _
  rw [Homeomorph.symm_apply_eq, Subtype.ext_iff]
  rfl

end BunG

section BunGPoint

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The trivial bundle `B × G → B`, `G` acting by right translation. -/
def trivialBundle (B : Type) [TopologicalSpace B] : PrincipalBundle.{0} G B :=
  letI : MulAction Gᵐᵒᵖ (B × G) :=
    { smul a x := (x.1, x.2 * a.unop)
      one_smul x := Prod.ext rfl (mul_one x.2)
      mul_smul a b x := Prod.ext rfl (mul_assoc _ _ _).symm }
  haveI : ContinuousSMul Gᵐᵒᵖ (B × G) := ⟨(continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst))⟩
  { E := B × G
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph := (Homeomorph.refl (B × G)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by simp
        target_eq := by simp
        proj_toFun := fun _ _ => rfl }, True.intro, fun _ _ _ => rfl⟩ }

/-- Over a base with one point, a principal bundle is isomorphic to the trivial one through
its local trivialisation at the point. -/
def isoTrivialOfSubsingleton {B : Type} [TopologicalSpace B] [Subsingleton B] (b₀ : B)
    (P : PrincipalBundle.{0} G B) : P ≅ trivialBundle G B :=
  let h := P.exists_trivialization b₀
  have hb : h.choose.baseSet = Set.univ :=
    Set.eq_univ_of_forall fun b => Subsingleton.elim b₀ b ▸ h.choose_spec.1
  have hs : h.choose.source = Set.univ := by rw [h.choose.source_eq, hb, Set.preimage_univ]
  have ht : h.choose.target = Set.univ := by rw [h.choose.target_eq, hb, Set.univ_prod_univ]
  let φ : P.E ≃ₜ (trivialBundle G B).E :=
    h.choose.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht
  have hsmul : ∀ (g : Gᵐᵒᵖ) p, φ (g • p) = g • φ p := fun g p =>
    Prod.ext (Subsingleton.elim _ _) (h.choose_spec.2 p (hs ▸ Set.mem_univ p) g.unop)
  { hom := PrincipalBundle.Hom.mk ⟨φ, φ.continuous⟩ (fun _ => Subsingleton.elim _ _) hsmul
    inv := PrincipalBundle.Hom.mk ⟨φ.symm, φ.symm.continuous⟩ (fun _ => Subsingleton.elim _ _)
      (fun g q => φ.injective (by
        change φ (φ.symm (g • q)) = φ (g • φ.symm q)
        rw [hsmul, φ.apply_symm_apply, φ.apply_symm_apply]))
    hom_inv_id := PrincipalBundle.Hom.ext (ContinuousMap.ext fun p => φ.symm_apply_apply p)
    inv_hom_id := PrincipalBundle.Hom.ext (ContinuousMap.ext fun q => φ.apply_symm_apply q) }

/-- Degenerate case (`Y` the oriented point): every principal `G`-bundle over a point is trivial,
so `Bun_G(pt)` has exactly one isomorphism class. Catches a carrier with no bundles over a point,
or with more than the principal bundles (`G`-spaces without local trivialisations).
Catalogue: qt-con-bung-functor-of-g-bundle-groupoids. -/
theorem bunG_signedOrientedPoint_card_isoClasses (s : Bool) :
    Nat.card (_root_.Quotient (isIsomorphicSetoid
      (ClosedOrientedManifold.bunG G
        (ClosedOrientedManifold.signedOrientedPoint s)).apex)) = 1 := by
  let Y := ClosedOrientedManifold.signedOrientedPoint s
  have : Subsingleton Y.carrier :=
    (Module.finrank_zero_iff.mp finrank_euclideanSpace_fin :
      Subsingleton (EuclideanSpace ℝ (Fin 0)))
  let b₀ : Y.carrier := (0 : EuclideanSpace ℝ (Fin 0))
  let P₀ : (ClosedOrientedManifold.bunG G Y).apex := ⟨trivialBundle G Y.carrier⟩
  have : Unique (_root_.Quotient (isIsomorphicSetoid (ClosedOrientedManifold.bunG G Y).apex)) :=
    { default := Quotient.mk _ P₀
      uniq := fun c => Quotient.inductionOn c fun P => Quotient.sound
        ⟨(Groupoid.isoEquivHom P P₀).symm ⟨isoTrivialOfSubsingleton G b₀ P.of⟩⟩ }
  exact Nat.card_unique

end BunGPoint

/-!
## The laws of `Fam_n`

Finiteness of groupoids (invariance under equivalence, `BG`, sets, the strict notion
`Groupoid.IsFinite` on the skeleton), the unit laws and the associativity of the composition of
correspondences in general, the symmetry, associativity and unit laws of the monoidal product,
the fact that identities, composites and products of finite correspondences are finite, the
identification of 1-cells with the spans of groupoids `Groupoid.Correspondence`, and the objects
and 1-morphisms of `Groupoid.Fam`.
-/

universe v u v₁ u₁ v₂ u₂ v₃ u₃ w w₁ w₂ w₃

open Groupoid

section Finiteness

/-- In a groupoid with finite automorphism groups every hom-set is finite. -/
theorem finite_hom_of_finite_aut {C : Type u} [Groupoid.{v} C] (h : ∀ z : C, Finite (z ⟶ z))
    (z w : C) : Finite (z ⟶ w) := by
  rcases isEmpty_or_nonempty (z ⟶ w) with h0 | ⟨⟨g⟩⟩
  · infer_instance
  · have := h z
    exact Finite.of_injective (fun f : z ⟶ w => f ≫ Groupoid.inv g) fun f f' hf => by
      simpa using congrArg (· ≫ g) hf

/-- Finiteness of a groupoid is invariant under equivalence. -/
theorem isEssentiallyFinite_of_equivalence {C : Type u₁} [Groupoid.{v₁} C] {D : Type u₂}
    [Groupoid.{v₂} D] (e : C ≌ D) (h : IsEssentiallyFinite C) : IsEssentiallyFinite D := by
  have := h.finite_isoClasses
  refine ⟨Finite.of_surjective (Quotient.map (sa := isIsomorphicSetoid C)
    (sb := isIsomorphicSetoid D) e.functor.obj fun _ _ hi => hi.elim fun i =>
      ⟨e.functor.mapIso i⟩) fun c => ?_, fun d => ?_⟩
  · induction c using Quotient.inductionOn with
    | h d => exact ⟨⟦e.inverse.obj d⟧, Quotient.sound ⟨e.counitIso.app d⟩⟩
  · have : Finite (e.symm.functor.obj d ⟶ e.symm.functor.obj d) := h.finite_aut (e.inverse.obj d)
    exact Finite.of_equiv _ (e.symm.fullyFaithfulFunctor.homEquiv (X := d) (Y := d)).symm

/-- The classifying groupoid `BG` of a group `G` is finite exactly when `G` is. -/
theorem isEssentiallyFinite_singleObj_iff (G : Type u) [Group G] :
    IsEssentiallyFinite (SingleObj G) ↔ Finite G :=
  ⟨fun h => h.finite_aut (SingleObj.star G),
    fun h => ⟨Finite.of_surjective _ Quotient.mk_surjective (α := Unit), fun _ => h⟩⟩

/-- One object with automorphism group `ℤ`: a single isomorphism class, yet not a finite
groupoid. -/
theorem not_isEssentiallyFinite_singleObj_int :
    ¬ IsEssentiallyFinite (SingleObj (Multiplicative ℤ)) := fun h =>
  haveI : Finite (Multiplicative ℤ) := (isEssentiallyFinite_singleObj_iff _).1 h
  not_finite (Multiplicative ℤ)

/-- A set, as a groupoid with identities only, is a finite groupoid exactly when it is finite. -/
theorem isEssentiallyFinite_discrete_iff (α : Type u) :
    IsEssentiallyFinite (Discrete α) ↔ Finite α := by
  constructor
  · intro h
    have := h.finite_isoClasses
    exact Finite.of_injective
      (fun n : α => (⟦⟨n⟩⟧ : _root_.Quotient (isIsomorphicSetoid (Discrete α)))) fun a b hab => by
        obtain ⟨i⟩ := Quotient.exact hab
        exact Discrete.eq_of_hom i.hom
  · intro h
    exact ⟨Finite.of_surjective (fun n : α =>
      (⟦⟨n⟩⟧ : _root_.Quotient (isIsomorphicSetoid (Discrete α))))
        fun c => Quotient.inductionOn c fun x => ⟨x.as, rfl⟩, fun _ => inferInstance⟩

/-- A groupoid with finitely many objects and finite hom-sets (`Groupoid.IsFinite`, the strict
notion used for Teleman's correspondence 2-category) is finite in the present sense. -/
theorem isEssentiallyFinite_of_isFinite (G : Type u) [Groupoid.{v} G] [Groupoid.IsFinite G] :
    IsEssentiallyFinite G :=
  have := Groupoid.IsFinite.finite (G := G)
  ⟨inferInstance, fun x => Groupoid.IsFinite.finite_hom x x⟩

/-- The skeleton of a groupoid is a groupoid. -/
@[reducible]
def skeletonGroupoid (G : Type u) [Groupoid.{v} G] : Groupoid (Skeleton G) :=
  Groupoid.ofIsIso fun {X Y} f => by
    have : IsIso ((fromSkeleton G).map f) := IsIso.of_groupoid _
    exact isIso_of_fully_faithful (fromSkeleton G) f

attribute [local instance] skeletonGroupoid in
/-- The two notions of finiteness agree up to equivalence: a groupoid is finite in the present
sense exactly when its skeleton has finitely many objects and finite hom-sets. -/
theorem isEssentiallyFinite_iff_isFinite_skeleton (G : Type u) [Groupoid.{v} G] :
    IsEssentiallyFinite G ↔ Groupoid.IsFinite (Skeleton G) := by
  constructor
  · intro h
    have h' := isEssentiallyFinite_of_equivalence (skeletonEquivalence G).symm h
    exact ⟨h.finite_isoClasses, finite_hom_of_finite_aut h'.finite_aut⟩
  · intro h
    exact isEssentiallyFinite_of_equivalence (skeletonEquivalence G)
      (isEssentiallyFinite_of_isFinite (Skeleton G))

/-- The strict notion is not invariant under equivalence: the codiscrete groupoid on `ℕ` is
finite in the present sense (it is equivalent to a point) but has infinitely many objects. -/
theorem not_isFinite_codiscrete : ¬ Groupoid.IsFinite (Codiscrete ℕ) := fun h =>
  haveI := h.finite
  haveI : Finite ℕ := Finite.of_injective (fun n : ℕ => (⟨n⟩ : Codiscrete ℕ))
    fun _ _ hab => congrArg Codiscrete.as hab
  not_finite ℕ

/-- The homotopy fibre product of finite groupoids over a groupoid with finite automorphism
groups is finite. -/
theorem isEssentiallyFinite_comma {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
    {T : Type u₃} [Groupoid.{v₃} T] (L : A ⥤ T) (R : B ⥤ T) (hA : IsEssentiallyFinite A)
    (hB : IsEssentiallyFinite B) (hT : ∀ t : T, Finite (t ⟶ t)) :
    IsEssentiallyFinite (Comma L R) := by
  have := hA.finite_isoClasses
  have := hB.finite_isoClasses
  have hhom := finite_hom_of_finite_aut hT
  refine ⟨?_, fun c => ?_⟩
  · have hfin : Finite (Σ p : _root_.Quotient (isIsomorphicSetoid A) ×
        _root_.Quotient (isIsomorphicSetoid B), L.obj p.1.out ⟶ R.obj p.2.out) :=
      have : ∀ p : _root_.Quotient (isIsomorphicSetoid A) ×
          _root_.Quotient (isIsomorphicSetoid B), Finite (L.obj p.1.out ⟶ R.obj p.2.out) :=
        fun p => hhom _ _
      inferInstance
    refine Finite.of_surjective (fun q : Σ p : _root_.Quotient (isIsomorphicSetoid A) ×
        _root_.Quotient (isIsomorphicSetoid B), L.obj p.1.out ⟶ R.obj p.2.out =>
      (⟦⟨q.1.1.out, q.1.2.out, q.2⟩⟧ : _root_.Quotient (isIsomorphicSetoid (Comma L R))))
      fun c => ?_
    induction c using Quotient.inductionOn with
    | h c =>
      obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid A) c.left
      obtain ⟨j⟩ := Quotient.mk_out (s := isIsomorphicSetoid B) c.right
      exact ⟨⟨(⟦c.left⟧, ⟦c.right⟧), L.map i.hom ≫ c.hom ≫ R.map j.inv⟩,
        Quotient.sound ⟨Comma.isoMk i j (by simp)⟩⟩
  · have := hA.finite_aut c.left
    have := hB.finite_aut c.right
    exact Finite.of_injective (fun f : c ⟶ c => (f.left, f.right))
      fun f g h => Comma.hom_ext f g (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2

/-- Composition of correspondences stays inside finite groupoids: the apex of `f ∘ g` is finite
when the apexes of `f` and `g` and the middle object are. -/
theorem isEssentiallyFinite_comp {B : Type u} [Groupoid.{u} B] {a b c : FamCell.{u, u} B}
    (f : FamCell.{u, u} (Comma a.toBase b.toBase)) (g : FamCell.{u, u} (Comma b.toBase c.toBase))
    (hf : IsEssentiallyFinite f.apex) (hg : IsEssentiallyFinite g.apex)
    (hb : IsEssentiallyFinite b.apex) : IsEssentiallyFinite (FamCell.comp f g).apex :=
  isEssentiallyFinite_comma _ _ hf hg hb.finite_aut

end Finiteness

/-- A commuting square of a groupoid, read with its horizontal arrows inverted. -/
theorem inv_square {C : Type u} [Groupoid.{v} C] {x x' y y' : C} {l : x ⟶ x'} {r : y ⟶ y'}
    {φ : x ⟶ y} {φ' : x' ⟶ y'} (h : l ≫ φ' = φ ≫ r) :
    r ≫ Groupoid.inv φ' = Groupoid.inv φ ≫ l :=
  calc r ≫ Groupoid.inv φ' = (Groupoid.inv φ ≫ φ) ≫ r ≫ Groupoid.inv φ' := by
        rw [Groupoid.inv_comp, Category.id_comp]
    _ = Groupoid.inv φ ≫ (φ ≫ r) ≫ Groupoid.inv φ' := by simp only [Category.assoc]
    _ = Groupoid.inv φ ≫ l := by rw [← h, Category.assoc, Groupoid.comp_inv, Category.comp_id]

section UnitLaws

variable {B : Type u} [Groupoid.{u} B] {a b : FamCell.{u, u} B}
  (f : FamCell.{u, u} (Comma a.toBase b.toBase))

/-- The functor `y ↦ (p₁ y, y, 𝟙)` from the apex of `f` to that of `id a ∘ f`. -/
def idCompInverse : f.apex ⥤ (FamCell.comp (FamCell.id a) f).apex where
  obj y := ⟨(f.toBase.obj y).left, y, 𝟙 _⟩
  map m := ⟨(f.toBase.map m).left, m, (Category.comp_id _).trans (Category.id_comp _).symm⟩
  map_id y := Comma.hom_ext _ _
    (congrArg CommaMorphism.left (f.toBase.map_id y) :
      (f.toBase.map (𝟙 y)).left = CommaMorphism.left (𝟙 (f.toBase.obj y))) rfl
  map_comp m m' := Comma.hom_ext _ _
    (congrArg CommaMorphism.left (f.toBase.map_comp m m') :
      (f.toBase.map (m ≫ m')).left = CommaMorphism.left (f.toBase.map m ≫ f.toBase.map m')) rfl

/-- The unit of the equivalence, `(x, y, φ) ≅ (p₁ y, y, 𝟙)` through `φ`. -/
def idCompUnit (X : Comma ((FamCell.id a).toBase ⋙ Comma.snd _ _) (f.toBase ⋙ Comma.fst _ _)) :
    X ≅ (idCompInverse f).obj X.right :=
  Comma.isoMk ((Groupoid.isoEquivHom _ _).symm X.hom) (Iso.refl _)
    ((Category.comp_id X.hom).trans ((Category.comp_id X.hom).symm.trans
      (congrArg (X.hom ≫ ·) (congrArg CommaMorphism.left (f.toBase.map_id X.right)).symm)))

/-- The equivalence between the apex of `id a ∘ f` and the apex of `f`. -/
def idCompEquivalence : (FamCell.comp (FamCell.id a) f).apex ≌ f.apex :=
  CategoryTheory.Equivalence.mk (Comma.snd _ _) (idCompInverse f)
    (NatIso.ofComponents (idCompUnit f) fun m => Comma.hom_ext _ _ m.w
      ((Category.comp_id m.right).trans (Category.id_comp m.right).symm))
    (NatIso.ofComponents (fun _ => Iso.refl _) fun m =>
      (Category.comp_id m).trans (Category.id_comp m).symm)

/-- The identity cell is a left unit for composition, in general. -/
theorem comp_id_left_equivalent : (FamCell.comp (FamCell.id a) f).Equivalent f := by
  refine ⟨idCompEquivalence f, ⟨NatIso.ofComponents (fun X : Comma ((FamCell.id a).toBase ⋙
    Comma.snd _ _) (f.toBase ⋙ Comma.fst _ _) => Comma.isoMk
    ((Groupoid.isoEquivHom _ _).symm X.hom).symm (Iso.refl _) ?_) fun {X Y} m => ?_⟩⟩
  · change a.toBase.map (Groupoid.inv X.hom) ≫ 𝟙 _ ≫ a.toBase.map X.hom ≫
      (f.toBase.obj X.right).hom = (f.toBase.obj X.right).hom ≫ b.toBase.map (𝟙 _)
    rw [Category.id_comp, ← a.toBase.map_comp_assoc, Groupoid.inv_comp, a.toBase.map_id,
      Category.id_comp, b.toBase.map_id, Category.comp_id]
  · exact Comma.hom_ext _ _ (inv_square m.w)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

end UnitLaws

section RightUnit

variable {B : Type u} [Groupoid.{u} B] {a b : FamCell.{u, u} B}
  (f : FamCell.{u, u} (Comma a.toBase b.toBase))

/-- The functor `y ↦ (y, p₂ y, 𝟙)` from the apex of `f` to that of `f ∘ id b`. -/
def compIdInverse : f.apex ⥤ (FamCell.comp f (FamCell.id b)).apex where
  obj y := ⟨y, (f.toBase.obj y).right, 𝟙 _⟩
  map m := ⟨m, (f.toBase.map m).right, (Category.comp_id _).trans (Category.id_comp _).symm⟩
  map_id y := Comma.hom_ext _ _ rfl
    (congrArg CommaMorphism.right (f.toBase.map_id y) :
      (f.toBase.map (𝟙 y)).right = CommaMorphism.right (𝟙 (f.toBase.obj y)))
  map_comp m m' := Comma.hom_ext _ _ rfl
    (congrArg CommaMorphism.right (f.toBase.map_comp m m') :
      (f.toBase.map (m ≫ m')).right = CommaMorphism.right (f.toBase.map m ≫ f.toBase.map m'))

/-- The unit of the equivalence, `(y, x, φ) ≅ (y, p₂ y, 𝟙)` through `φ⁻¹`. -/
def compIdUnit (X : Comma (f.toBase ⋙ Comma.snd _ _) ((FamCell.id b).toBase ⋙ Comma.fst _ _)) :
    X ≅ (compIdInverse f).obj X.left :=
  Comma.isoMk (Iso.refl _) ((Groupoid.isoEquivHom _ _).symm X.hom).symm (by
    change (f.toBase.map (𝟙 X.left)).right ≫ 𝟙 _ = X.hom ≫ Groupoid.inv X.hom
    rw [Groupoid.comp_inv, Category.comp_id, f.toBase.map_id]; rfl)

/-- The equivalence between the apex of `f ∘ id b` and the apex of `f`. -/
def compIdEquivalence : (FamCell.comp f (FamCell.id b)).apex ≌ f.apex :=
  CategoryTheory.Equivalence.mk (Comma.fst _ _) (compIdInverse f)
    (NatIso.ofComponents (compIdUnit f) fun m => Comma.hom_ext _ _
      ((Category.comp_id m.left).trans (Category.id_comp m.left).symm) (inv_square m.w))
    (NatIso.ofComponents (fun _ => Iso.refl _) fun m =>
      (Category.comp_id m).trans (Category.id_comp m).symm)

/-- The identity cell is a right unit for composition, in general. -/
theorem comp_id_right_equivalent : (FamCell.comp f (FamCell.id b)).Equivalent f := by
  refine ⟨compIdEquivalence f, ⟨NatIso.ofComponents (fun X : Comma (f.toBase ⋙ Comma.snd _ _)
    ((FamCell.id b).toBase ⋙ Comma.fst _ _) => Comma.isoMk (Iso.refl _)
    ((Groupoid.isoEquivHom _ _).symm X.hom) ?_) fun {X Y} m => ?_⟩⟩
  · change a.toBase.map (𝟙 _) ≫ (f.toBase.obj X.left).hom ≫ b.toBase.map X.hom ≫ 𝟙 _ =
      (f.toBase.obj X.left).hom ≫ b.toBase.map X.hom
    rw [a.toBase.map_id, Category.id_comp, Category.comp_id]
  · exact Comma.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm) m.w

end RightUnit

section Assoc

variable {B : Type u} [Groupoid.{u} B] {a b c d : FamCell.{u, u} B}
  (f : FamCell.{u, u} (Comma a.toBase b.toBase)) (g : FamCell.{u, u} (Comma b.toBase c.toBase))
  (h : FamCell.{u, u} (Comma c.toBase d.toBase))

/-- Re-bracketing `((y_f, y_g, φ), y_h, ψ) ↦ (y_f, (y_g, y_h, ψ), φ)`. -/
def assocFunctor :
    (FamCell.comp (FamCell.comp f g) h).apex ⥤ (FamCell.comp f (FamCell.comp g h)).apex where
  obj X := ⟨X.left.left, ⟨X.left.right, X.right, X.hom⟩, X.left.hom⟩
  map m := ⟨m.left.left, ⟨m.left.right, m.right, m.w⟩, m.left.w⟩

/-- Re-bracketing `(y_f, (y_g, y_h, ψ), φ) ↦ ((y_f, y_g, φ), y_h, ψ)`. -/
def assocInverse :
    (FamCell.comp f (FamCell.comp g h)).apex ⥤ (FamCell.comp (FamCell.comp f g) h).apex where
  obj X := ⟨⟨X.left, X.right.left, X.hom⟩, X.right.right, X.right.hom⟩
  map m := ⟨⟨m.left, m.right.left, m.w⟩, m.right.right, m.right.w⟩

/-- The two bracketings of a triple composite have equivalent apexes. -/
def assocEquivalence :
    (FamCell.comp (FamCell.comp f g) h).apex ≌ (FamCell.comp f (FamCell.comp g h)).apex :=
  CategoryTheory.Equivalence.mk (assocFunctor f g h) (assocInverse f g h)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun m =>
      (Category.comp_id m).trans (Category.id_comp m).symm)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun m =>
      (Category.comp_id m).trans (Category.id_comp m).symm)

/-- Composition of correspondences is associative up to equivalence. -/
theorem comp_assoc_equivalent :
    (FamCell.comp (FamCell.comp f g) h).Equivalent (FamCell.comp f (FamCell.comp g h)) := by
  refine ⟨assocEquivalence f g h, ⟨NatIso.ofComponents (fun X : Comma ((FamCell.comp f g).toBase ⋙
    Comma.snd _ _) (h.toBase ⋙ Comma.fst _ _) => Comma.isoMk (Iso.refl _) (Iso.refl _) ?_)
    fun {X Y} m => ?_⟩⟩
  · change a.toBase.map (𝟙 _) ≫ ((f.toBase.obj X.left.left).hom ≫ b.toBase.map X.left.hom ≫
        (g.toBase.obj X.left.right).hom) ≫ c.toBase.map X.hom ≫ (h.toBase.obj X.right).hom =
      ((f.toBase.obj X.left.left).hom ≫ b.toBase.map X.left.hom ≫
        (g.toBase.obj X.left.right).hom ≫ c.toBase.map X.hom ≫ (h.toBase.obj X.right).hom) ≫
          d.toBase.map (𝟙 _)
    rw [a.toBase.map_id, d.toBase.map_id, Category.id_comp, Category.comp_id]
    simp only [Category.assoc]
  · exact Comma.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

end Assoc

section Tensor

/-- The monoidal product is symmetric: `a × b ≃ b × a` over the point. -/
theorem tensorObj_comm_equivalent (a : FamCell.{v₁, u₁} (Discrete PUnit.{w₁ + 1}))
    (b : FamCell.{v₂, u₂} (Discrete PUnit.{w₂ + 1})) :
    (FamCell.tensorObj.{w₁, w₂, w₃} a b).Equivalent (FamCell.tensorObj.{w₂, w₁, w₃} b a) :=
  ⟨Prod.braiding a.apex b.apex,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _⟩⟩

/-- The monoidal product is associative: `(a × b) × c ≃ a × (b × c)` over the point. -/
theorem tensorObj_assoc_equivalent (a : FamCell.{v₁, u₁} (Discrete PUnit.{w + 1}))
    (b : FamCell.{v₂, u₂} (Discrete PUnit.{w + 1}))
    (c : FamCell.{v₃, u₃} (Discrete PUnit.{w + 1})) :
    (FamCell.tensorObj.{w, w, w} (FamCell.tensorObj.{w, w, w} a b) c).Equivalent
      (FamCell.tensorObj.{w, w, w} a (FamCell.tensorObj.{w, w, w} b c)) :=
  ⟨prod.associativity a.apex b.apex c.apex,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _⟩⟩

/-- The point is a left unit for the monoidal product, in general. -/
theorem tensorObj_unit_left_equivalent (a : FamCell.{u, u} (Discrete PUnit.{u + 1})) :
    (FamCell.tensorObj.{u, u, u} FamCell.unit.{u} a).Equivalent a :=
  ⟨prod.leftUnitorEquivalence _,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _⟩⟩

/-- The point is a right unit for the monoidal product, in general. -/
theorem tensorObj_unit_right_equivalent (a : FamCell.{u, u} (Discrete PUnit.{u + 1})) :
    (FamCell.tensorObj.{u, u, u} a FamCell.unit.{u}).Equivalent a :=
  ⟨prod.rightUnitorEquivalence _,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _⟩⟩

/-- The product of two finite groupoids is finite. -/
theorem isEssentiallyFinite_prod {A : Type u₁} [Groupoid.{v₁} A] {B : Type u₂} [Groupoid.{v₂} B]
    (hA : IsEssentiallyFinite A) (hB : IsEssentiallyFinite B) : IsEssentiallyFinite (A × B) := by
  have := hA.finite_isoClasses
  have := hB.finite_isoClasses
  refine ⟨Finite.of_surjective (fun p : _root_.Quotient (isIsomorphicSetoid A) ×
      _root_.Quotient (isIsomorphicSetoid B) =>
    (⟦(p.1.out, p.2.out)⟧ : _root_.Quotient (isIsomorphicSetoid (A × B)))) fun c => ?_, fun p => ?_⟩
  · induction c using Quotient.inductionOn with
    | h c =>
      obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid A) c.1
      obtain ⟨j⟩ := Quotient.mk_out (s := isIsomorphicSetoid B) c.2
      exact ⟨(⟦c.1⟧, ⟦c.2⟧), Quotient.sound ⟨i.prod j⟩⟩
  · have := hA.finite_aut p.1
    have := hB.finite_aut p.2
    exact inferInstanceAs (Finite ((p.1 ⟶ p.1) × (p.2 ⟶ p.2)))

/-- The monoidal product stays inside finite groupoids. -/
theorem isEssentiallyFinite_tensorObj (a : FamCell.{v₁, u₁} (Discrete PUnit.{w₁ + 1}))
    (b : FamCell.{v₂, u₂} (Discrete PUnit.{w₂ + 1})) (ha : IsEssentiallyFinite a.apex)
    (hb : IsEssentiallyFinite b.apex) :
    IsEssentiallyFinite (FamCell.tensorObj.{w₁, w₂, w₃} a b).apex :=
  isEssentiallyFinite_prod ha hb

/-- The monoidal unit is a finite groupoid. -/
theorem isEssentiallyFinite_unit : IsEssentiallyFinite FamCell.unit.{u}.apex :=
  ⟨Finite.of_surjective (fun _ : Unit =>
    (⟦⟨PUnit.unit⟩⟧ : _root_.Quotient (isIsomorphicSetoid (Discrete PUnit.{u + 1}))))
      fun c => Quotient.inductionOn c fun _ => ⟨(), rfl⟩,
    fun x : Discrete PUnit.{u + 1} => (Finite.of_subsingleton : Finite (x ⟶ x))⟩

/-- The identity cell of a finite groupoid is a finite correspondence. -/
theorem isEssentiallyFinite_id {B : Type u} [Groupoid.{v} B] (a : FamCell.{v₁, u₁} B)
    (ha : IsEssentiallyFinite a.apex) : IsEssentiallyFinite (FamCell.id a).apex := ha

end Tensor

section Span

variable {a b c : FamCell.{u, u} (Discrete PUnit.{u + 1})}

/-- A 1-cell of `Fam_n` between objects `a` and `b`, read as a span `a ← C → b` of
groupoids (the correspondences of Teleman's `Cor_2`). -/
def toCorrespondence (f : FamCell.{u, u} (Comma a.toBase b.toBase)) :
    Groupoid.Correspondence.{u} a.apex b.apex :=
  ⟨f.apex, f.toBase ⋙ Comma.fst _ _, f.toBase ⋙ Comma.snd _ _⟩

/-- A span `a ← C → b` of groupoids as a 1-cell of `Fam_n`. -/
def ofCorrespondence (X : Groupoid.Correspondence.{u} a.apex b.apex) :
    FamCell.{u, u} (Comma a.toBase b.toBase) where
  apex := X.apex
  toBase :=
    { obj x := ⟨X.fst.obj x, X.snd.obj x, eqToHom (Subsingleton.elim _ _)⟩
      map m := ⟨X.fst.map m, X.snd.map m, Subsingleton.elim _ _⟩ }

/-- Every span of groupoids is the span of a 1-cell. -/
theorem toCorrespondence_ofCorrespondence (X : Groupoid.Correspondence.{u} a.apex b.apex) :
    toCorrespondence (ofCorrespondence X) = X := rfl

/-- A 1-cell is determined by its span, up to equivalence. -/
theorem ofCorrespondence_toCorrespondence_equivalent
    (f : FamCell.{u, u} (Comma a.toBase b.toBase)) :
    (ofCorrespondence (toCorrespondence f)).Equivalent f :=
  ⟨CategoryTheory.Equivalence.refl, ⟨NatIso.ofComponents
    (fun _ => Comma.isoMk (Iso.refl _) (Iso.refl _) (Subsingleton.elim _ _))
    fun _ => Comma.hom_ext _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)⟩⟩

/-- Composition of 1-cells is the composition of spans by the homotopy fibre product over the
middle groupoid. -/
theorem toCorrespondence_comp (f : FamCell.{u, u} (Comma a.toBase b.toBase))
    (g : FamCell.{u, u} (Comma b.toBase c.toBase)) :
    toCorrespondence (FamCell.comp f g) = (toCorrespondence f).comp (toCorrespondence g) := rfl

/-- The identity cell is the identity span `a ← a → a`. -/
theorem toCorrespondence_id (a : FamCell.{u, u} (Discrete PUnit.{u + 1})) :
    toCorrespondence (FamCell.id a) = Groupoid.Correspondence.id a.apex := rfl

end Span

section FamN

/-- Being equivalent over the base is reflexive. -/
theorem equivalent_refl {B : Type u} [Groupoid.{v} B] (a : FamCell.{v₁, u₁} B) : a.Equivalent a :=
  ⟨CategoryTheory.Equivalence.refl, ⟨Functor.leftUnitor _⟩⟩

/-- Being equivalent over the base is symmetric. -/
theorem equivalent_symm {B : Type u} [Groupoid.{v} B] {a b : FamCell.{v₁, u₁} B}
    (h : a.Equivalent b) : b.Equivalent a := by
  obtain ⟨e, ⟨φ⟩⟩ := h
  exact ⟨e.symm, ⟨Functor.isoWhiskerLeft e.inverse φ.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.counitIso b.toBase ≪≫ Functor.leftUnitor _⟩⟩

/-- Being equivalent over the base is transitive. -/
theorem equivalent_trans {B : Type u} [Groupoid.{v} B] {a b c : FamCell.{v₁, u₁} B}
    (h : a.Equivalent b) (h' : b.Equivalent c) : a.Equivalent c := by
  obtain ⟨e, ⟨φ⟩⟩ := h
  obtain ⟨e', ⟨φ'⟩⟩ := h'
  exact ⟨e.trans e', ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.functor φ' ≪≫ φ⟩⟩

/-- The relation generated by equivalence over the base, on the cells with a given property, is
equivalence over the base. -/
theorem equivalent_of_eqvGen {B : Type u} [Groupoid.{v} B] {p : FamCell.{v₁, u₁} B → Prop}
    {a b : {a : FamCell.{v₁, u₁} B // p a}}
    (h : Relation.EqvGen (fun a b : {a : FamCell.{v₁, u₁} B // p a} => a.1.Equivalent b.1) a b) :
    a.1.Equivalent b.1 := by
  induction h with
  | rel _ _ h => exact h
  | refl _ => exact equivalent_refl _
  | symm _ _ _ ih => exact equivalent_symm ih
  | trans _ _ _ _ _ ih ih' => exact equivalent_trans ih ih'

/-- The object of `Fam_n` that a finite groupoid is. -/
def famObj (X : {X : FamCell.{v, u} (Discrete PUnit.{v + 1}) // IsEssentiallyFinite X.apex}) :
    Groupoid.Fam.{v, u} 0 :=
  Quot.mk _ X

/-- The objects of `Fam_0` are the finite groupoids, two of them being the same object exactly
when they are equivalent. -/
theorem famObj_eq_iff
    {X Y : {X : FamCell.{v, u} (Discrete PUnit.{v + 1}) // IsEssentiallyFinite X.apex}} :
    famObj X = famObj Y ↔ X.1.Equivalent Y.1 := by
  exact ⟨fun h => equivalent_of_eqvGen (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- Every object of `Fam_0` is a finite groupoid. -/
theorem famObj_surjective : Function.Surjective famObj.{v, u} := fun x => Quot.exists_rep x

/-- Only finite groupoids are objects of `Fam_0`: a representative of an object, picked by the
axiom of choice, is a finite groupoid. -/
theorem isEssentiallyFinite_out (x : Groupoid.Fam.{0, 0} 0) :
    IsEssentiallyFinite (Quot.out x).1.apex :=
  (Quot.out x).2

/-- The codiscrete groupoid on `ℕ` and the point, which are equivalent and have different sets
of objects, are the same object of `Fam_0`. -/
theorem famObj_codiscrete_eq_pt :
    famObj ⟨codiscreteObj, isEssentiallyFinite_codiscrete⟩ = famObj ptFin :=
  fam_zero_codiscrete_eq_pt

/-- The point and the empty groupoid are different objects of `Fam_0`. -/
theorem famObj_pt_ne_empty :
    famObj ptFin ≠ famObj ⟨⟨Discrete PEmpty.{1}, Functor.empty _⟩, isEssentiallyFinite_empty⟩ :=
  fun h => (show ¬ Nonempty (Discrete PEmpty.{1}) from fun ⟨⟨x⟩⟩ => x.elim)
    ((nonempty_iff_of_equivalent (famObj_eq_iff.1 h)).1 ⟨⟨PUnit.unit⟩⟩)

/-- `Fam_0` has more than one object. -/
theorem exists_ne_fam_zero : ∃ x y : Groupoid.Fam.{0, 0} 0, x ≠ y :=
  ⟨_, _, famObj_pt_ne_empty⟩

/-- The 1-morphism of `Fam_1` that a span of finite groupoids `X ← C → Y` is. -/
def famHom (X Y : {X : FamCell.{v, u} (Discrete PUnit.{v + 1}) // IsEssentiallyFinite X.apex})
    (C : {C : FamCell.{v, max u v} (Comma X.1.toBase Y.1.toBase) // IsEssentiallyFinite C.apex}) :
    Groupoid.Fam.{v, u} 1 :=
  ⟨X, Y, Quot.mk _ C⟩

/-- In `Fam_1` the top cells are spans of finite groupoids, two of them between the same objects
being the same 1-morphism exactly when they are equivalent over both feet. -/
theorem famHom_eq_iff
    {X Y : {X : FamCell.{v, u} (Discrete PUnit.{v + 1}) // IsEssentiallyFinite X.apex}}
    {C D : {C : FamCell.{v, max u v} (Comma X.1.toBase Y.1.toBase) //
      IsEssentiallyFinite C.apex}} :
    famHom X Y C = famHom X Y D ↔ C.1.Equivalent D.1 := by
  refine ⟨fun h => ?_, fun h => congrArg (fun c => (⟨X, Y, c⟩ : Groupoid.Fam.{v, u} 1))
    (Quot.sound h)⟩
  exact equivalent_of_eqvGen (Quot.eqvGen_exact
    (eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2))

/-- Source and target of a 1-morphism of `Fam_1` are objects, and every 1-morphism is a span. -/
theorem fam_one_exists_rep (f : Groupoid.Fam.{v, u} 1) : ∃ X Y C, f = famHom X Y C := by
  obtain ⟨X, Y, c⟩ := f
  obtain ⟨C, rfl⟩ := Quot.exists_rep c
  exact ⟨X, Y, C, rfl⟩

/-- `Fam_1` has two different 1-morphisms with the same source and the same target: the empty
correspondence from the point to itself and the correspondence `pt ← pt → pt`. -/
theorem exists_ne_fam_one_same_ends :
    ∃ f g : Groupoid.Fam.{0, 0} 1, f.1 = g.1 ∧ f.2.1 = g.2.1 ∧ f ≠ g :=
  ⟨famHom ptFin ptFin ⟨span (Discrete PEmpty.{1}), isEssentiallyFinite_empty⟩,
    famHom ptFin ptFin ⟨span (Discrete PUnit.{1}), isEssentiallyFinite_pt⟩, rfl, rfl,
    fam_one_empty_ne_pt⟩

/-- The two points `false`, `true` with their finiteness, as an object of `Fam_n`. -/
abbrev boolFin : {X : FamCell.{0, 0} (Discrete PUnit.{1}) // IsEssentiallyFinite X.apex} :=
  ⟨⟨Discrete Bool, Functor.star _⟩, (isEssentiallyFinite_discrete_iff Bool).2 inferInstance⟩

/-- The span `pt ← pt → {false, true}` whose right leg picks the point `b`. -/
abbrev spanBool (b : Bool) : FamCell.{0, 0} (Comma ptObj.toBase boolFin.1.toBase) :=
  ⟨Discrete PUnit.{1}, (Functor.const _).obj ⟨⟨⟨⟩⟩, ⟨b⟩, 𝟙 _⟩⟩

/-- A 1-morphism of `Fam_1` remembers its legs, not only its apex: the two spans
`pt ← pt → {false, true}` whose right legs pick the two points have the same apex, the point,
and are different 1-morphisms from the point to the two-point groupoid. -/
theorem famHom_spanBool_true_ne_false :
    famHom ptFin boolFin ⟨spanBool true, isEssentiallyFinite_pt⟩ ≠
      famHom ptFin boolFin ⟨spanBool false, isEssentiallyFinite_pt⟩ := fun h => by
  obtain ⟨e, ⟨i⟩⟩ := famHom_eq_iff.1 h
  exact Bool.false_ne_true (Discrete.eq_of_hom (i.hom.app ⟨⟨⟩⟩).right)

end FamN

end CorrespondenceSanity

end FiniteGroupoids

section PointPullPush

section Aux

open CategoryTheory CategoryTheory.Bicategory

/-- Integration through mutually inverse 1-cells whiskers the cell. -/
theorem GaugeTheorySanity.integral_aux {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {z a b : B} (L L' : z ⟶ a)
    (ev : a ⟶ b) (k : b ⟶ a) (h₁ : ev ≫ k = 𝟙 a) (h₂ : k ≫ ev = 𝟙 b) (p q : a ⟶ a)
    (γ : L ≫ p ⟶ L' ≫ q) (e₁ : (L ≫ ev) ≫ k = L ≫ (ev ≫ k) ≫ p)
    (e₂ : L' ≫ (ev ≫ k) ≫ q = (L' ≫ ev) ≫ k) :
    ∃ (e : _) (e' : _),
      (Bicategory.rightUnitor (L ≫ ev)).inv ≫ (L ≫ ev) ◁ eqToHom h₂.symm ≫
        (Bicategory.associator _ _ _).inv ≫
        (eqToHom e₁ ≫
          L ◁ ((𝟙 ev ▷ k ≫ eqToHom h₁) ▷ p ≫ (Bicategory.leftUnitor _).hom) ≫ γ ≫
          L' ◁ ((Bicategory.leftUnitor _).inv ≫ eqToHom h₁.symm ▷ q) ≫ eqToHom e₂) ▷ ev ≫
        (Bicategory.associator _ _ _).hom ≫
        (L' ≫ ev) ◁ (k ◁ 𝟙 ev) ≫ (L' ≫ ev) ◁ eqToHom h₂ ≫
          (Bicategory.rightUnitor (L' ≫ ev)).hom =
      eqToHom e ≫ γ ▷ ev ≫ eqToHom e' := by
  have hp : L ≫ p = L := by
    have := congrArg (· ≫ 𝟙 a) e₁
    simpa [h₁] using this.symm
  have hq : L' ≫ q = L' := by simpa [h₁] using e₂
  refine ⟨by rw [hp], by rw [hq], ?_⟩
  simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    Bicategory.Strict.associator_eqToIso]

end Aux

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
open SSet SSet.FamilySumSanity

universe u

namespace GaugeTheorySanity

local instance homCategoryQCatP (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C : QCat.{u}}

/-- The singular set of the point is terminal. -/
def isTerminalSingPoint : Limits.IsTerminal (singPoint.{u}) :=
  Limits.IsTerminal.isTerminalObj TopCat.toSSet _ TopCat.isTerminalPUnit

open Bicategory in
/-- For mutually inverse 1-cells the two units agree. -/
theorem unit_eq_aux {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (h₁ : f ≫ g = 𝟙 a) (h₂ : g ≫ f = 𝟙 b) :
    (Bicategory.leftUnitor f).inv ≫ eqToHom h₁.symm ▷ f ≫ (Bicategory.associator f g f).hom =
      𝟙 f ≫ (Bicategory.rightUnitor f).inv ≫ f ◁ eqToHom h₂.symm := by
  simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    Bicategory.Strict.associator_eqToIso]

/-- On the one-point space the norm is the identity: evaluation is both colimit and limit. -/
theorem isAmbidexterityTransformation_point (C : QCat.{u}) (v : singPoint.{u} _⦋0⦌) :
    IsAmbidexterityTransformation C singPoint (pointHomology C v)
      (𝟙 (localSystemEval singPoint C v)) := by
  have hiso : IsIso (toUnit singPoint.{u}) :=
    Limits.isIso_of_isTerminal isTerminalSingPoint isTerminalTensorUnit _
  have htriv : trivialFibrations (toUnit singPoint.{u}) :=
    fun _ _ i _ => inferInstance
  refine ⟨inferInstance, ⟨0, htriv⟩, .contractible _ _ _ _ _ ?_ htriv ?_⟩
  · refine ⟨constLocalSystem _ C, localSystemEval _ C PUnit.unit, ?_, ?_, ?_⟩
    · exact const_comp_eval _ C _
    · apply ObjectProperty.hom_ext
      change (lift (SSet.const PUnit.unit) (𝟙 _) ≫ (ihom.ev (𝟙_ SSet.{u})).app C.obj) ≫
        curry (snd (𝟙_ SSet.{u}) C.obj) = 𝟙 _
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
      erw [whiskerLeft_snd]
      rw [comp_lift_assoc, SSet.comp_const, Category.comp_id]
      conv_rhs => rw [← Category.id_comp ((ihom.ev (𝟙_ SSet.{u})).app C.obj)]
      congr 1
    · exact Family.constLocalSystem_pullback _ C
  · exact unit_eq_aux (eval_comp_const_singPoint C v) (const_comp_eval _ C v)

/-- The span of points `* ← * → *` with a given label. -/
def pointHom {χ χ' : singPoint.{u} ⟶ C.obj} (T : singPoint.{u} ⊗ Δ[1] ⟶ C.obj)
    (h₀ : SSet.ι₀ ≫ T = χ) (h₁ : SSet.ι₁ ≫ T = χ') :
    (pointFamily χ).Hom (pointFamily χ') where
  apex := TopCat.of PUnit.{u + 1}
  toProd := ⟨fun x => (x, x), by fun_prop⟩
  transformation := T
  transformation_zero := h₀.trans rfl
  transformation_one := h₁.trans rfl

open Bicategory in
/-- Pull-push along a span of points is the label, evaluated at the point. -/
theorem sum_pointHom {χ χ' : singPoint.{u} ⟶ C.obj} (T : singPoint.{u} ⊗ Δ[1] ⟶ C.obj)
    (h₀ : SSet.ι₀ ≫ T = χ) (h₁ : SSet.ι₁ ≫ T = χ') (v : singPoint.{u} _⦋0⦌) :
    ∃ (e : _) (e' : _),
      (pointHom T h₀ h₁).sum (pointHomology C v) (pointHomology C v) (pointHomology C v)
        (𝟙 _) (𝟙 _) =
      eqToHom e ≫ (pointHom T h₀ h₁).transformationCell ▷ localSystemEval singPoint C v ≫
        eqToHom e' := by
  exact integral_aux (pointFamily χ).localSystemObj (pointFamily χ').localSystemObj
    (localSystemEval singPoint C v) (constLocalSystem singPoint C)
    (eval_comp_const_singPoint C v) (const_comp_eval _ C v)
    (localSystemPullback (pointHom T h₀ h₁).fstMap C)
    (localSystemPullback (pointHom T h₀ h₁).sndMap C)
    (pointHom T h₀ h₁).transformationCell _ _

end GaugeTheorySanity

end PointPullPush

section DiscreteTarget

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace GaugeTheorySanity

local instance homCategoryQCatT (a b : SSet.QCat.{0}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable (M : Type)

/-- The discrete category on `M` as a quasicategory. -/
abbrev discreteTarget : SSet.QCat.{0} := ⟨nerve (Discrete M), inferInstance⟩

variable {M}

/-- A simplex of the nerve of a discrete category is determined by its first vertex. -/
theorem nerve_discrete_ext {n : SimplexCategoryᵒᵖ} {a b : (nerve (Discrete M)).obj n}
    (h : a.obj 0 = b.obj 0) : a = b := by
  have key : ∀ (c : (nerve (Discrete M)).obj n) i, c.obj i = c.obj 0 :=
    fun c i => (Discrete.ext (Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le i))))).symm
  refine CategoryTheory.Functor.ext (fun i => ((key a i).trans h).trans (key b i).symm) ?_
  intros
  exact Subsingleton.elim _ _

/-- Maps into the nerve of a discrete category are determined on vertices. -/
theorem hom_discrete_ext {Y : SSet.{0}} {f g : Y ⟶ nerve (Discrete M)}
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y => ?_)
  apply nerve_discrete_ext
  have key : ∀ k : Y ⟶ nerve (Discrete M),
      (k.app n y).obj 0 = (k.app _ (Y.map (SimplexCategory.const ⦋0⦌ n.unop 0).op y)).obj 0 :=
    fun k => (congrArg (fun s : ComposableArrows _ 0 => s.obj 0)
      (NatTrans.naturality_apply k (SimplexCategory.const ⦋0⦌ n.unop 0).op y)).symm
  rw [key f, key g, h]

/-- A homotopy into a discrete nerve is constant. -/
theorem homotopy_discrete_constant {X : SSet.{0}} (T : X ⊗ Δ[1] ⟶ nerve (Discrete M)) :
    T = fst _ _ ≫ SSet.ι₀ ≫ T := by
  apply hom_discrete_ext
  rintro ⟨x, p⟩
  have key : ∀ q : (Δ[1] : SSet.{0}) _⦋0⦌,
      T.app _ (x, q) = T.app _ (x, SSet.stdSimplex.obj₀Equiv.symm 0) := by
    intro q
    let y : (X ⊗ Δ[1] : SSet.{0}) _⦋1⦌ :=
      (X.σ 0 x, SSet.stdSimplex.objEquiv.symm (𝟙 _))
    have hy : (T.app _ y).obj 0 = (T.app _ y).obj 1 :=
      Discrete.ext (Discrete.eq_of_hom ((T.app _ y).map (homOfLE (Fin.zero_le 1))))
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective q
    have hv : ∀ i : Fin 2, (T.app _ (x, SSet.stdSimplex.obj₀Equiv.symm i)).obj 0 =
        (T.app _ y).obj i := by
      intro i
      have hn := NatTrans.naturality_apply T (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op y
      have hyi : (X ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op y =
          (x, SSet.stdSimplex.obj₀Equiv.symm i) := by
        refine Prod.ext ?_ ?_
        · change X.map _ (X.map _ x) = x
          rw [← Functor.map_comp_apply, ← op_comp,
            Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ _) (𝟙 _)]
          simp
        · exact SSet.stdSimplex.ext _ _ fun j => rfl
      rw [hyi] at hn
      exact congrArg (fun s : ComposableArrows _ 0 => s.obj 0) hn
    apply nerve_discrete_ext
    fin_cases i
    · rfl
    · exact (hv 1).trans (hy.symm.trans (hv 0).symm)
  exact key p

/-- A homotopy into local systems with values in a discrete nerve is constant. -/
theorem homotopy_ihom_constant {X Y : SSet.{0}}
    (T : Y ⊗ Δ[1] ⟶ (ihom X).obj (nerve (Discrete M))) : T = fst _ _ ≫ SSet.ι₀ ≫ T := by
  apply uncurry_injective
  rw [← cancel_epi (α_ X Y Δ[1]).hom, homotopy_discrete_constant ((α_ _ _ _).hom ≫ uncurry T)]
  simp only [uncurry_natural_left, ← Category.assoc]
  refine congrArg (fun k => k ≫ uncurry T) ?_
  ext <;> simp [SSet.ι₀]

/-- An edge of such a mapping space is degenerate. -/
theorem edge_eq {X Y : SSet.{0}}
    (e : ((ihom Y).obj ((ihom X).obj (nerve (Discrete M)))) _⦋1⦌) :
    e = ((ihom Y).obj ((ihom X).obj (nerve (Discrete M)))).σ 0
      (((ihom Y).obj ((ihom X).obj (nerve (Discrete M)))).δ 1 e) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, ← SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left]
  conv_lhs => rw [homotopy_ihom_constant (uncurry _)]
  simp only [← Category.assoc]
  refine congrArg (fun k => k ≫ uncurry (SSet.yonedaEquiv.symm e)) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [SSet.ι₀]
  · simp only [Category.assoc, SSet.ι₀, lift_snd, whiskerLeft_snd, SSet.comp_const]
    rw [SSet.stdSimplex.δ_one_eq_const]
    simp

open SimplicialObject.Truncated in
/-- 2-cells into local systems with values in a discrete category are unique. -/
theorem subsingleton_twoCell (X : SSet.{0}) (A : SSet.QCat.{0})
    (f g : A ⟶ SSet.localSystems X (discreteTarget M)) : Subsingleton (f ⟶ g) := by
  let S : SSet.Truncated 2 :=
    (SSet.truncation 2).obj ((ihom A.obj).obj ((ihom X).obj (nerve (Discrete M))))
  let W : MorphismProperty S.HomotopyCategory := fun x y k => ∃ h : x = y, k = eqToHom h
  have : W.IsMultiplicative :=
    { id_mem := fun x => ⟨rfl, rfl⟩
      comp_mem := fun k l ⟨h, hk⟩ ⟨h', hl⟩ => ⟨h.trans h', by rw [hk, hl, eqToHom_trans]⟩ }
  have hW : W = ⊤ := SSet.Truncated.HomotopyCategory.morphismProperty_eq_top fun {x y} e => by
    have hedge : e.edge = S.map (SimplexCategory.Truncated.σ₂ 0).op x := by
      conv_rhs => rw [← e.src_eq]
      exact edge_eq e.edge
    have hxy : x = y := by
      rw [← e.tgt_eq, hedge]
      exact ((SSet.Truncated.Edge.id x).tgt_eq).symm
    subst hxy
    refine ⟨rfl, ?_⟩
    rw [show e = SSet.Truncated.Edge.id x from SSet.Truncated.Edge.ext hedge]
    simp
  refine ⟨fun α β => CatEnrichedOrdinary.Hom.ext _ _ ?_⟩
  obtain ⟨h, hα⟩ := (hW ▸ trivial : W (CatEnrichedOrdinary.Hom.base α))
  obtain ⟨h', hβ⟩ := (hW ▸ trivial : W (CatEnrichedOrdinary.Hom.base β))
  rw [hα, hβ]

section Target

variable [CommMonoid M]

/-- Multiplication on the nerve of the discrete category on `M`. -/
def discreteMul : (nerve (Discrete M) ⊗ nerve (Discrete M) : SSet.{0}) ⟶ nerve (Discrete M) where
  app n := TypeCat.ofHom fun p =>
    { obj := fun i => ⟨(p.1.obj i).as * (p.2.obj i).as⟩
      map := fun g => Discrete.eqToHom (congrArg₂ (· * ·) (Discrete.eq_of_hom (p.1.map g))
        (Discrete.eq_of_hom (p.2.map g))) }
  naturality _ _ _ := rfl

/-- The discrete category on a commutative monoid, with its multiplication and unit. -/
def discreteTensorTarget (M : Type) [CommMonoid M] : SSet.TensorTarget (discreteTarget M) where
  tensor := discreteMul
  one := ComposableArrows.mk₀ ⟨1⟩
  tensor_assoc := ⟨eqToIso (congrArg SSet.vertexObj (hom_discrete_ext fun _ =>
    nerve_discrete_ext (Discrete.ext (mul_assoc _ _ _).symm)))⟩
  tensor_unit := ⟨eqToIso (congrArg SSet.vertexObj (hom_discrete_ext fun _ =>
    nerve_discrete_ext (Discrete.ext (one_mul _))))⟩
  tensor_comm := ⟨eqToIso (congrArg SSet.vertexObj (hom_discrete_ext fun _ =>
    nerve_discrete_ext (Discrete.ext (mul_comm _ _))))⟩

end Target

section Paste

variable {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z] {X : Type}

/-- Locally constant functions on two closed pieces that agree on the overlap, pasted. -/
theorem exists_paste {j₁ : A → Z} {j₂ : B → Z} (h₁ : Topology.IsClosedEmbedding j₁)
    (h₂ : Topology.IsClosedEmbedding j₂) (hu : Set.range j₁ ∪ Set.range j₂ = Set.univ)
    (f : LocallyConstant A X) (g : LocallyConstant B X)
    (hfg : ∀ a b, j₁ a = j₂ b → f a = g b) :
    ∃! k : LocallyConstant Z X, (∀ a, k (j₁ a) = f a) ∧ ∀ b, k (j₂ b) = g b := by
  have hex : ∀ z, ∃ x, (∀ a, j₁ a = z → f a = x) ∧ ∀ b, j₂ b = z → g b = x := by
    intro z
    rcases (hu.symm ▸ Set.mem_univ z : z ∈ Set.range j₁ ∪ Set.range j₂) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨f a, fun a' h => congrArg f (h₁.injective h), fun b h => (hfg a b h.symm).symm⟩
    · exact ⟨g b, fun a h => hfg a b h, fun b' h => congrArg g (h₂.injective h)⟩
  choose k hk₁ hk₂ using hex
  have hclosed : ∀ s : Set X, IsClosed (k ⁻¹' s) := by
    intro s
    have : k ⁻¹' s = j₁ '' (f ⁻¹' s) ∪ j₂ '' (g ⁻¹' s) := by
      ext z
      constructor
      · intro hz
        rcases (hu.symm ▸ Set.mem_univ z : z ∈ Set.range j₁ ∪ Set.range j₂) with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact .inl ⟨a, by simpa [hk₁ _ a rfl] using hz, rfl⟩
        · exact .inr ⟨b, by simpa [hk₂ _ b rfl] using hz, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · simpa [hk₁ _ a rfl] using ha
        · simpa [hk₂ _ b rfl] using hb
    rw [this]
    exact (h₁.isClosedMap _ (⟨f.isLocallyConstant sᶜ⟩ : IsClosed (f ⁻¹' s))).union
      (h₂.isClosedMap _ (⟨g.isLocallyConstant sᶜ⟩ : IsClosed (g ⁻¹' s)))
  refine ⟨⟨k, fun s => by simpa [Set.preimage_compl] using (hclosed sᶜ).isOpen_compl⟩,
    ⟨fun a => (hk₁ _ a rfl).symm, fun b => (hk₂ _ b rfl).symm⟩, ?_⟩
  intro k' hk'
  ext z
  rcases (hu.symm ▸ Set.mem_univ z : z ∈ Set.range j₁ ∪ Set.range j₂) with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact (hk'.1 a).trans (hk₁ _ a rfl)
  · exact (hk'.2 b).trans (hk₂ _ b rfl)

end Paste

section Theory

open ClosedOrientedManifold Manifold

variable [CommMonoid M] {n : ℕ} (X : Type)

/-- The fields on a space: locally constant maps to the finite set `X`, with the discrete topology. -/
abbrev fields (Z : Type) [TopologicalSpace Z] : TopCat.{0} :=
  TopCat.discrete.obj (LocallyConstant Z X)

/-- A discrete space of fields as a family with label the unit. -/
abbrev fieldFamily (Z : Type) [TopologicalSpace Z] : SSet.Family (discreteTarget M) :=
  ⟨fields X Z, SSet.const (ComposableArrows.mk₀ ⟨1⟩)⟩

/-- The restriction correspondence of a bordism. -/
def fieldHom {Y₀ Y₁ : ClosedOrientedManifold.{0} n} (W : Cobordism Y₀ Y₁) :
    (fieldFamily (M := M) X Y₀).Hom (fieldFamily X Y₁) where
  apex := fields X W.W
  toProd := ⟨fun f => (f.comap ⟨W.inclIn, W.isSmoothEmbedding_inclIn.isEmbedding.continuous⟩,
    f.comap ⟨W.inclOut, W.isSmoothEmbedding_inclOut.isEmbedding.continuous⟩),
    continuous_of_discreteTopology⟩
  transformation := SSet.const (ComposableArrows.mk₀ ⟨1⟩)
  transformation_zero := rfl
  transformation_one := rfl

omit [CommMonoid M] in
/-- Cells with values in a discrete category agree as soon as their spans do. -/
theorem cell_equivalent {A B : SSet.Family (discreteTarget M)}
    (φ ψ : SSet.Family.Cell A B) (e : φ.toCorrespondence.apex ≃ₜ ψ.toCorrespondence.apex)
    (h : ∀ x, ψ.toCorrespondence.toProd (e x) = φ.toCorrespondence.toProd x) :
    φ.Equivalent ψ :=
  ⟨e.toHomotopyEquiv,
    (ContinuousMap.Homotopy.refl φ.toCorrespondence.toProd).cast (ContinuousMap.ext h).symm rfl,
    (subsingleton_twoCell _ _ _ _).elim _ _⟩

omit [CommMonoid M] in
/-- Pulled back local systems agree as soon as they agree at the points. -/
theorem pullbackObj_eq {A B : SSet.Family (discreteTarget M)} {T : TopCat.{0}}
    {p : C(T, A.space)} {q : C(T, B.space)}
    (h : ∀ y, A.localSystem.app _ ((TopCat.toSSet.map (TopCat.ofHom p)).app (Opposite.op ⦋0⦌) y) =
      B.localSystem.app _ ((TopCat.toSSet.map (TopCat.ofHom q)).app (Opposite.op ⦋0⦌) y)) :
    A.pullbackObj p = B.pullbackObj q := by
  apply ObjectProperty.hom_ext
  rw [SSet.Family.pullbackObj, SSet.Family.pullbackObj, SSet.Family.localSystemObj_pullback_hom,
    SSet.Family.localSystemObj_pullback_hom]
  refine congrArg curry (congrArg (fun k => CategoryStruct.comp (CartesianMonoidalCategory.fst _ _) k) ?_)
  exact hom_discrete_ext fun y => h y

/-- A bijection of discrete spaces is a homeomorphism. -/
def discreteHomeo {α β : Type} (e : α ≃ β) :
    ↥(TopCat.discrete.obj α) ≃ₜ ↥(TopCat.discrete.obj β) :=
  Equiv.toHomeomorphOfDiscrete (X := ↥(TopCat.discrete.obj α)) (Y := ↥(TopCat.discrete.obj β)) e

/-- Mutually inverse 2-cells exist between equal labels. -/
def equivOfHomeomorph {A B : SSet.Family (discreteTarget M)} (e : A.space ≃ₜ B.space)
    (h : A.pullbackObj (ContinuousMap.id _) = B.pullbackObj e.toHomotopyEquiv.toFun) :
    SSet.Family.Equiv A B :=
  ⟨e.toHomotopyEquiv, eqToIso h⟩

/-- Fields on a disjoint union are pairs of fields. -/
def fieldsSum {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
    (j₁ : C(A, Z)) (j₂ : C(B, Z)) (h₁ : Topology.IsClosedEmbedding j₁)
    (h₂ : Topology.IsClosedEmbedding j₂) (hc : IsCompl (Set.range j₁) (Set.range j₂)) :
    ↥(fields X Z) ≃ₜ ↥(fields X A) × ↥(fields X B) :=
  Equiv.toHomeomorphOfDiscrete <| Equiv.ofBijective (α := LocallyConstant Z X) (β := LocallyConstant A X × LocallyConstant B X) (fun k => (k.comap j₁, k.comap j₂)) (by
    have hno : ∀ a b, j₁ a ≠ j₂ b := fun a b h =>
      Set.disjoint_left.mp hc.disjoint ⟨a, h⟩ ⟨b, rfl⟩
    have hu : Set.range j₁ ∪ Set.range j₂ = Set.univ := hc.sup_eq_top
    constructor
    · intro k k' h
      exact (exists_paste h₁ h₂ hu (k.comap j₁) (k.comap j₂) fun a b h => (hno a b h).elim).unique
        ⟨fun _ => rfl, fun _ => rfl⟩
        ⟨fun a => (DFunLike.congr_fun (congrArg Prod.fst h) a).symm,
          fun b => (DFunLike.congr_fun (congrArg Prod.snd h) b).symm⟩
    · rintro ⟨f, g⟩
      obtain ⟨k, ⟨hf, hg⟩, -⟩ := exists_paste h₁ h₂ hu f g fun a b h => (hno a b h).elim
      exact ⟨k, Prod.ext (LocallyConstant.ext hf) (LocallyConstant.ext hg)⟩)

/-- The theory of fields with values in a finite set `X`: `Y ↦ Map(Y, X)`, with trivial label. -/
def mappingTheory : HomotopyGaugeTheory.ClassicalTheory (discreteTensorTarget M) n where
  obj Y := fieldFamily X Y
  map W := fieldHom X W
  map_diffeomorphic {Y₀ Y₁ W W'} := by
    rintro ⟨φ, -, hin, hout⟩
    refine cell_equivalent _ _ (discreteHomeo
      (Equiv.mk (α := LocallyConstant W.W X) (fun f => f.comap ⟨φ.symm, φ.symm.continuous⟩)
        (fun f => f.comap ⟨φ, φ.continuous⟩) ?_ ?_)) ?_
    · intro f; ext x; exact congrArg f (φ.symm_apply_apply x)
    · intro f; ext x; exact congrArg f (φ.apply_symm_apply x)
    · intro (f : LocallyConstant W.W X)
      refine Prod.ext (LocallyConstant.ext fun y => ?_) (LocallyConstant.ext fun y => ?_)
      · exact congrArg f ((congrArg φ.symm (congrFun hin y).symm).trans (φ.symm_apply_apply _))
      · exact congrArg f ((congrArg φ.symm (congrFun hout y).symm).trans (φ.symm_apply_apply _))
  map_gluing {Y₀ Y₁ Y₂ W₁ W₂ W} := by
    rintro ⟨j₁, j₂, hj₁, e₁, -, hj₂, e₂, -, -, -, hu, hi, hm, hin, hout⟩
    let F₁ : TopCat.Correspondence (fields X Y₀) (fields X Y₁) :=
      ⟨fields X W₁.W, (fieldHom (M := M) X W₁).toProd⟩
    let F₂ : TopCat.Correspondence (fields X Y₁) (fields X Y₂) :=
      ⟨fields X W₂.W, (fieldHom (M := M) X W₂).toProd⟩
    have hpath : ∀ t : (F₁.comp F₂).apex,
        ∀ s, t.1.2.1 s = (F₁.toProd t.1.1).2 := fun t s =>
      ((PreconnectedSpace.constant inferInstance t.1.2.1.continuous).trans t.2.1)
    let π₁ : (F₁.comp F₂).apex → LocallyConstant W₁.W X := fun t => t.1.1
    let π₂ : (F₁.comp F₂).apex → LocallyConstant W₂.W X := fun t => t.1.2.2
    have hagree : ∀ t : (F₁.comp F₂).apex, ∀ a b, j₁ a = j₂ b → π₁ t a = π₂ t b := by
      intro t a b h
      obtain ⟨y, hy⟩ : j₁ a ∈ Set.range (j₁ ∘ W₁.inclOut) := hi ▸ ⟨⟨a, rfl⟩, ⟨b, h.symm⟩⟩
      obtain rfl : W₁.inclOut y = a := e₁.injective hy
      obtain rfl : W₂.inclIn y = b := e₂.injective ((congrFun hm y).symm.trans h)
      have h' : (π₁ t).comap ⟨W₁.inclOut, W₁.isSmoothEmbedding_inclOut.isEmbedding.continuous⟩ =
          (π₂ t).comap ⟨W₂.inclIn, W₂.isSmoothEmbedding_inclIn.isEmbedding.continuous⟩ :=
        (hpath t 1).symm.trans t.2.2
      exact DFunLike.congr_fun h' y
    let g : LocallyConstant W.W X → (F₁.comp F₂).apex := fun k =>
      ⟨(k.comap ⟨j₁, hj₁.continuous⟩, ContinuousMap.const _ ((k.comap ⟨j₁, hj₁.continuous⟩).comap
          ⟨W₁.inclOut, W₁.isSmoothEmbedding_inclOut.isEmbedding.continuous⟩),
        k.comap ⟨j₂, hj₂.continuous⟩),
        rfl, LocallyConstant.ext fun y => congrArg k (congrFun hm y)⟩
    have hbij : Function.Bijective g := by
      constructor
      · intro k k' h
        have h1 := congrArg π₁ h
        have h2 := congrArg π₂ h
        ext z
        rcases (hu.symm ▸ Set.mem_univ z : z ∈ Set.range j₁ ∪ Set.range j₂) with
            ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact DFunLike.congr_fun h1 a
        · exact DFunLike.congr_fun h2 b
      · intro t
        obtain ⟨k, ⟨ha, hb⟩, -⟩ := exists_paste e₁ e₂ hu (π₁ t) (π₂ t) (hagree t)
        refine ⟨k, Subtype.ext (Prod.ext (LocallyConstant.ext ha)
          (Prod.ext (ContinuousMap.ext fun s => ?_) (LocallyConstant.ext hb)))⟩
        exact (LocallyConstant.ext fun y => ha _).trans (hpath t s).symm
    have hdisc : DiscreteTopology (F₁.comp F₂).apex :=
      DiscreteTopology.of_continuous_injective
        (f := fun t : (F₁.comp F₂).apex => (t.1.1, t.1.2.2))
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_snd).comp continuous_subtype_val))
        (fun t t' h => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Subtype.ext (Prod.ext h1 (Prod.ext (ContinuousMap.ext fun s =>
            ((hpath t s).trans (congrArg (fun f => (F₁.toProd f).2) h1)).trans (hpath t' s).symm)
            h2)))
    refine cell_equivalent _ _ (Equiv.toHomeomorphOfDiscrete (X := ↥(fields X W.W)) (Y := ↥(F₁.comp F₂).apex)
      (Equiv.ofBijective g hbij)) fun (k : LocallyConstant W.W X) => ?_
    exact Prod.ext (LocallyConstant.ext fun y => congrArg k (congrFun hin y))
      (LocallyConstant.ext fun y => congrArg k (congrFun hout y))
  map_cylinder {Y W} := by
    rintro ⟨F, h0, h1⟩
    let p : C(W.W, Y) := ⟨fun w => (F.symm w).1, continuous_fst.comp F.symm.continuous⟩
    let i : C(Y, W.W) := ⟨W.inclIn, W.isSmoothEmbedding_inclIn.isEmbedding.continuous⟩
    have hconst : ∀ (f : LocallyConstant W.W X) y t, f (F (y, t)) = f (F (y, 0)) := fun f y t =>
      (f.isLocallyConstant.comp_continuous
        (F.continuous.comp (Continuous.prodMk_right y))).apply_eq_of_preconnectedSpace t 0
    refine cell_equivalent _ _ (discreteHomeo
      (Equiv.mk (α := LocallyConstant W.W X) (fun f => f.comap i) (fun g => g.comap p) ?_ ?_)) ?_
    · intro f; ext w
      obtain ⟨⟨y, t⟩, rfl⟩ := F.surjective w
      change f (W.inclIn (F.symm (F (y, t))).1) = _
      rw [F.symm_apply_apply, ← h0]
      exact (hconst f y t).symm
    · intro g; ext y
      change g (F.symm (W.inclIn y)).1 = g y
      rw [← h0, F.symm_apply_apply]
    · intro (f : LocallyConstant W.W X)
      refine Prod.ext rfl (LocallyConstant.ext fun y => ?_)
      change f (W.inclIn y) = f (W.inclOut y)
      exact ((congrArg f (h0 y)).symm.trans ((hconst f y 1).symm.trans (congrArg f (h1 y))))
  obj_empty Y hY :=
    ⟨equivOfHomeomorph
      ((discreteHomeo (β := PUnit)
        { toFun := fun _ => PUnit.unit
          invFun := fun _ => (⟨isEmptyElim, .of_discrete _⟩ : LocallyConstant Y X)
          left_inv := fun f => LocallyConstant.ext isEmptyElim
          right_inv := fun _ => rfl }).trans
        (@Homeomorph.homeomorphOfUnique _ PUnit _ _ (inferInstanceAs (Unique PUnit)) _)) (pullbackObj_eq fun _ => rfl)⟩
  prodEquiv {Y Y' Z} i i' h :=
    equivOfHomeomorph (fieldsSum X ⟨i, h.1.isEmbedding.continuous⟩
      ⟨i', h.2.1.isEmbedding.continuous⟩
      (h.1.isEmbedding.continuous.isClosedEmbedding h.1.isEmbedding.injective)
      (h.2.1.isEmbedding.continuous.isClosedEmbedding h.2.1.isEmbedding.injective) h.2.2.2.2)
      (pullbackObj_eq fun _ => nerve_discrete_ext (Discrete.ext (one_mul (1 : M)).symm))
  map_disjointUnion W W' V a a' b b' ha hb := by
    rintro ⟨k, k', hk, hk', -, -, hc, hia, hia', hob, hob'⟩
    refine cell_equivalent _ _ (fieldsSum X ⟨k, hk.isEmbedding.continuous⟩
      ⟨k', hk'.isEmbedding.continuous⟩
      (hk.isEmbedding.continuous.isClosedEmbedding hk.isEmbedding.injective)
      (hk'.isEmbedding.continuous.isClosedEmbedding hk'.isEmbedding.injective) hc) fun (f : LocallyConstant _ X) => ?_
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> refine LocallyConstant.ext fun y => ?_
    · exact congrArg f (congrFun hia y)
    · exact congrArg f (congrFun hia' y)
    · exact congrArg f (congrFun hob y)
    · exact congrArg f (congrFun hob' y)

end Theory

end GaugeTheorySanity

end DiscreteTarget


namespace GaugeTheorySanity

open CategoryTheory CategoryTheory.Bicategory ClosedOrientedManifold Simplicial

local instance homCategoryQCatV (a b : SSet.QCat.{0}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- The value does not depend on the chosen colimit functor, up to isomorphism. -/
theorem quantumTheory_independent {C : SSet.QCat.{0}} {M : SSet.TensorTarget C} {n : ℕ}
    (I : HomotopyGaugeTheory.ClassicalTheory M n) (N : ClosedOrientedManifold.{0} n)
    (H H' : SSet.LocalSystemHomology (TopCat.toSSet.obj (I.obj N).space) C) :
    Nonempty (HomotopyGaugeTheory.quantumTheory I N H ≅
      HomotopyGaugeTheory.quantumTheory I N H') :=
  ⟨whiskerLeftIso (I.obj N).localSystemObj
    (Iso.mk ((conjugateEquiv H'.homologyAdj H.homologyAdj).symm (𝟙 _))
      ((conjugateEquiv H.homologyAdj H'.homologyAdj).symm (𝟙 _))
      (conjugateEquiv_symm_comm _ _ (Category.comp_id _))
      (conjugateEquiv_symm_comm _ _ (Category.comp_id _)))⟩

/-- The empty manifold has a contractible space of fields. -/
theorem obj_empty_contractible {C : SSet.QCat.{0}} {M : SSet.TensorTarget C} {n : ℕ}
    (I : HomotopyGaugeTheory.ClassicalTheory M n) (Y : ClosedOrientedManifold.{0} n)
    (hY : IsEmpty Y) : ContractibleSpace (I.obj Y).space := by
  obtain ⟨e⟩ := I.obj_empty Y hY
  have : ContractibleSpace (SSet.Family.unit M.one).space :=
    inferInstanceAs (ContractibleSpace PUnit)
  exact e.toHomotopyEquiv.contractibleSpace

/-- Non-example: no classical theory gives the empty manifold two points. -/
theorem no_theory_bool_empty {C : SSet.QCat.{0}} {M : SSet.TensorTarget C} {n : ℕ}
    (I : HomotopyGaugeTheory.ClassicalTheory M n) (Y : ClosedOrientedManifold.{0} n)
    (hY : IsEmpty Y) : IsEmpty ((I.obj Y).space ≃ₜ Bool) := by
  refine ⟨fun e => ?_⟩
  have := obj_empty_contractible I Y hY
  exact Bool.false_ne_true (PreconnectedSpace.constant
    (inferInstance : PreconnectedSpace (I.obj Y).space) (f := (e : (I.obj Y).space → Bool))
    e.continuous (x := e.symm false) (y := e.symm true) |>.trans (e.apply_symm_apply true) |>
      (e.apply_symm_apply false).symm.trans)

/-- The example theory has one field value per point: on a point, `Map(pt, Bool)` has two
elements. -/
theorem mappingTheory_point (s : Bool) :
    Nat.card ((mappingTheory (M := Multiplicative (ZMod 2)) (n := 0) Bool).obj
      (signedOrientedPoint s)).space = 2 := by
  let Y := signedOrientedPoint s
  have : Subsingleton Y.carrier :=
    (Module.finrank_zero_iff.mp finrank_euclideanSpace_fin :
      Subsingleton (EuclideanSpace ℝ (Fin 0)))
  let y₀ : Y.carrier := (0 : EuclideanSpace ℝ (Fin 0))
  refine (Nat.card_congr (?_ : LocallyConstant Y Bool ≃ Bool)).trans (by simp)
  exact ⟨fun f => f y₀, fun b => LocallyConstant.const _ b,
    fun f => LocallyConstant.ext fun y => congrArg f (Subsingleton.elim _ _), fun _ => rfl⟩

variable (M : Type) [CommMonoid M] (n : ℕ)

/-- The trivial theory: a point everywhere, labelled by the unit. -/
def pointTheory : HomotopyGaugeTheory.ClassicalTheory (discreteTensorTarget M) n where
  obj _ := SSet.FamilySumSanity.pointFamily (SSet.const (ComposableArrows.mk₀ ⟨1⟩))
  map _ := pointHom (SSet.const (ComposableArrows.mk₀ ⟨1⟩)) rfl rfl
  map_diffeomorphic _ := cell_equivalent _ _ (Homeomorph.refl _) fun _ => rfl
  map_gluing _ := cell_equivalent _ _
    { toFun := fun _ => ⟨(PUnit.unit, ContinuousMap.const _ PUnit.unit, PUnit.unit), rfl, rfl⟩
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Prod.ext rfl (Prod.ext (ContinuousMap.ext fun _ => rfl) rfl))
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const } fun _ => rfl
  map_cylinder _ := cell_equivalent _ _ (Homeomorph.refl _) fun _ => rfl
  obj_empty _ _ := ⟨equivOfHomeomorph (Homeomorph.refl _) (pullbackObj_eq fun _ => rfl)⟩
  prodEquiv _ _ _ := equivOfHomeomorph (Homeomorph.prodUnique PUnit PUnit).symm
    (pullbackObj_eq fun _ => nerve_discrete_ext (Discrete.ext (one_mul (1 : M)).symm))
  map_disjointUnion _ _ _ _ _ _ _ _ _ _ :=
    cell_equivalent _ _ (Homeomorph.prodUnique PUnit PUnit).symm fun _ => rfl

/-- `F = Sum ∘ I` on the trivial theory is the unit of the target, not any other object. -/
theorem quantumTheory_pointTheory (N : ClosedOrientedManifold.{0} n)
    (v : SSet.FamilySumSanity.singPoint.{0} _⦋0⦌) :
    (HomotopyGaugeTheory.quantumTheory (pointTheory M n) N
      (SSet.FamilySumSanity.pointHomology _ v)).hom =
      SSet.const (ComposableArrows.mk₀ ⟨1⟩) :=
  SSet.FamilySumSanity.sumObj_pointFamily _ v

/-- On a bordism of the trivial theory the quantum theory is the pull-push of the label. -/
theorem quantumTheoryHom_pointTheory {Y₀ Y₁ : ClosedOrientedManifold.{0} n}
    (W : Cobordism Y₀ Y₁) (v : SSet.FamilySumSanity.singPoint.{0} _⦋0⦌) :
    HomotopyGaugeTheory.quantumTheoryHom (pointTheory M n) W
      (SSet.FamilySumSanity.pointHomology _ v) (SSet.FamilySumSanity.pointHomology _ v)
      (SSet.FamilySumSanity.pointHomology _ v) (Iso.refl _) (Iso.refl _)
      (isAmbidexterityTransformation_point _ v) (isAmbidexterityTransformation_point _ v) =
    (pointHom (C := discreteTarget M) (SSet.const (ComposableArrows.mk₀ ⟨1⟩)) rfl rfl).sum
      (SSet.FamilySumSanity.pointHomology _ v) (SSet.FamilySumSanity.pointHomology _ v)
      (SSet.FamilySumSanity.pointHomology _ v) (𝟙 _) (𝟙 _) :=
  rfl

end GaugeTheorySanity
