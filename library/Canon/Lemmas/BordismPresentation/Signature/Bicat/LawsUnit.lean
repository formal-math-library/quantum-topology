/-
Associativity and unit laws of the operations by chosen gluings.
-/
import Canon.Lemmas.Bordism.BordismBicatCells
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Bicategory
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Composites
import Canon.Lemmas.BordismPresentation.Signature.Laws.Assoc
import Canon.Lemmas.BordismPresentation.Signature.Laws.PieceMap
import Canon.Lemmas.BordismPresentation.Signature.Laws.Structural

/-!
# Associativity and units

The operations by chosen gluings are associative vertically and their identities are units, for
both compositions.  A representative of an identity or of a unitor is a segment times a surface of
weight zero; gluing it transports the weights of the other piece, whose inclusion is a piece map,
and the classes of bordisms below agree.

## Main definitions

* `BordismPresentation.Signature.IsNeutral`: gluing pieces which are good at the seam and of
  weight zero transports the weights.

## Main results

* `GluingData.vcomp_assoc`, `GluingData.id_vcomp`, `GluingData.vcomp_id`,
  `GluingData.hcomp_leftUnit`, `GluingData.hcomp_rightUnit`.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

/-- Gluing transports the weights of one piece when the other has weight zero and is good at the
seam, for stacked gluings, or is a segment times an identity, for horizontal ones. -/
structure IsNeutral : Prop where
  stacked_left {A B : Obj} {f g h : CSig.Hom A B} {x : TwoHom f g} {y : TwoHom g h}
    {z : TwoHom f h} {j₁ : x.bordism.carrier → z.bordism.carrier}
    {j₂ : y.bordism.carrier → z.bordism.carrier} {i₁ : x.bounding.carrier → z.bounding.carrier}
    {i₂ : y.bounding.carrier → z.bounding.carrier} : IsStackedGluing x y z j₁ j₂ i₁ i₂ →
    IsSourceGood y → y.bounding.HasZeroSignature → Transports x z j₁ i₁
  stacked_right {A B : Obj} {f g h : CSig.Hom A B} {x : TwoHom f g} {y : TwoHom g h}
    {z : TwoHom f h} {j₁ : x.bordism.carrier → z.bordism.carrier}
    {j₂ : y.bordism.carrier → z.bordism.carrier} {i₁ : x.bounding.carrier → z.bounding.carrier}
    {i₂ : y.bounding.carrier → z.bounding.carrier} : IsStackedGluing x y z j₁ j₂ i₁ i₂ →
    IsTargetGood x → x.bounding.HasZeroSignature → Transports y z j₂ i₂
  horizontal_right {A B : Obj} {e : CSig.Hom A A} {g g' : CSig.Hom A B} {h h' : CSig.Hom A B}
    {a₁ : e.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {b₁ : e.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
    {k₁ : e.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : e.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {x : TwoHom e e} {y : TwoHom g g'} {z : TwoHom h h'}
    {j : x.bordism.carrier → z.bordism.carrier} {j' : y.bordism.carrier → z.bordism.carrier}
    {i : x.bounding.carrier → z.bounding.carrier} {i' : y.bounding.carrier → z.bounding.carrier} :
    IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i' → e.IsProductOver id →
    (Class.mk x.bordism).IsMappingCylinder id → x.bounding.HasZeroSignature →
    Transports y z j' i'
  horizontal_left {A B : Obj} {e : CSig.Hom B B} {f f' : CSig.Hom A B} {h h' : CSig.Hom A B}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : e.bordism.carrier → h.bordism.carrier}
    {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : e.bordism.carrier → h'.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : e.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : e.bounding.carrier → h'.bounding.carrier}
    {x : TwoHom f f'} {y : TwoHom e e} {z : TwoHom h h'}
    {j : x.bordism.carrier → z.bordism.carrier} {j' : y.bordism.carrier → z.bordism.carrier}
    {i : x.bounding.carrier → z.bounding.carrier} {i' : y.bounding.carrier → z.bounding.carrier} :
    IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i' → e.IsProductOver id →
    (Class.mk y.bordism).IsMappingCylinder id → y.bounding.HasZeroSignature →
    Transports x z j i

variable {A B : Obj}

/-- The identity of a surface extends over the bounding 3-manifold. -/
theorem extendsOverBounding_id (f : CSig.Hom A B) :
    ExtendsOverBounding (f := f) (g := f) id :=
  isFillable_id_iff.1 (IsFillable.refl f)

/-- The sides of a segment times a surface are joined to the source and the target. -/
theorem segments_of_isMappingCylinder {f g : CSig.Hom A B} (y : TwoHom f g)
    {ψ : f.bordism.carrier → g.bordism.carrier}
    (hψ : (Class.mk y.bordism).IsMappingCylinder ψ) :
    (∀ s, y.bordism.sourceCollar (halfLineMk 0, s) ∈
      connectedComponent (y.bordism.targetCollar (halfLineMk 0, ψ s))) ∧
    (∀ v, ∃ s, y.bordism.sourceCollar (halfLineMk 0, s) ∈ connectedComponent v) ∧
    ∀ v, ∃ t, y.bordism.targetCollar (halfLineMk 0, t) ∈ connectedComponent v := by
  obtain ⟨e, -, e0, e1, -, -⟩ := exists_homeomorph_of_isMappingCylinder y hψ
  have key : ∀ (u u' : Icc (0 : ℝ) 1) s, e (u, s) ∈ connectedComponent (e (u', s)) :=
    fun u u' s => mem_connectedComponent_map (f := fun v : Icc (0 : ℝ) 1 => e (v, s))
      (e.continuous.comp (by fun_prop))
      (PreconnectedSpace.connectedComponent_eq_univ u' ▸ mem_univ u)
  refine ⟨fun s => by rw [← e0, ← e1]; exact key _ _ _, fun v => ?_, fun v => ?_⟩ <;>
    obtain ⟨⟨u, s⟩, rfl⟩ := e.surjective v
  · exact ⟨s, e0 s ▸ key _ _ _⟩
  · exact ⟨ψ s, e1 s ▸ key _ _ _⟩

/-- Every component of a segment times a cylinder meets both sides. -/
theorem sides_of_isMappingCylinder {A : Obj}
    {S : HomOver A A (BordismB.cylinder A.manifold)} (y : TwoHom S.toHom S.toHom)
    (hψ : (Class.mk y.bordism).IsMappingCylinder id) :
    (∀ v, ∃ c, y.bordism.inCollar (halfLineMk 0, c) ∈ connectedComponent v) ∧
      ∀ v, ∃ c, y.bordism.outCollar (halfLineMk 0, c) ∈ connectedComponent v := by
  obtain ⟨e, -, -, -, eI, eO⟩ := exists_homeomorph_of_isMappingCylinder y hψ
  have key : ∀ (u : Icc (0 : ℝ) 1) (r : Icc (0 : ℝ) 1) (s : (BordismB.cylinder A.manifold).carrier),
      e (u, (cylinderDiffeomorph A.manifold).symm (r, (cylinderDiffeomorph A.manifold s).2)) ∈
        connectedComponent (e (u, s)) := fun u r s => by
    have h := mem_connectedComponent_map (f := fun v : Icc (0 : ℝ) 1 =>
        e (u, (cylinderDiffeomorph A.manifold).symm (v, (cylinderDiffeomorph A.manifold s).2)))
      (e.continuous.comp (continuous_const.prodMk
        ((cylinderDiffeomorph A.manifold).symm.continuous.comp (by fun_prop))))
      (a := r) (b := (cylinderDiffeomorph A.manifold s).1)
      (PreconnectedSpace.connectedComponent_eq_univ (cylinderDiffeomorph A.manifold s).1 ▸
        mem_univ _)
    rwa [Prod.mk.eta, Diffeomorph.symm_apply_apply] at h
  constructor <;> intro v <;> obtain ⟨⟨u, s⟩, rfl⟩ := e.surjective v
  · refine ⟨(cylinderDiffeomorph A.manifold).symm (u, (cylinderDiffeomorph A.manifold s).2), ?_⟩
    rw [← eI]
    have h := key u ⟨0, by simp⟩ s
    rwa [← cylinderDiffeomorph_inCollar_zero, Diffeomorph.symm_apply_apply] at h
  · refine ⟨(cylinderDiffeomorph A.manifold).symm (u, (cylinderDiffeomorph A.manifold s).2), ?_⟩
    rw [← eO]
    have h := key u ⟨1, by simp⟩ s
    rwa [← cylinderDiffeomorph_outCollar_zero, Diffeomorph.symm_apply_apply] at h

/-- The left unit diffeomorphism moves every point of the surface within its component. -/
theorem leftUnitDiffeo_glueR_mem {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)
    (w : W.carrier) :
    leftUnitDiffeo W 1 one_pos (glueR (BordismB.cylinder M) W w) ∈ connectedComponent w := by
  obtain ⟨σ, -, -, hσ, hoff⟩ := exists_leftUnitDiffeo_form W (δ := 1) one_pos
  by_cases hw : w ∈ W.inCollar '' {q | q.1.1 0 < 1}
  · obtain ⟨⟨t, x⟩, -, rfl⟩ := hw
    rw [hσ]
    have h := mem_connectedComponent_map (f := fun s : ℝ => W.inCollar (halfLineMk s, x))
      (W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
        (continuous_halfLineMk.prodMk continuous_const))
      (a := halfLineCoord (σ t)) (b := halfLineCoord t)
      (PreconnectedSpace.connectedComponent_eq_univ (halfLineCoord t) ▸ mem_univ _)
    rwa [halfLineMk_coord, halfLineMk_coord] at h
  · rw [hoff w hw]
    exact mem_connectedComponent

/-- The right unit diffeomorphism moves every point of the surface within its component. -/
theorem rightUnitDiffeo_glueL_mem {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)
    (w : W.carrier) :
    rightUnitDiffeo W 1 one_pos (glueL W (BordismB.cylinder N) w) ∈ connectedComponent w := by
  obtain ⟨σ, -, -, hσ, hoff⟩ := exists_rightUnitDiffeo_form W (δ := 1) one_pos
  by_cases hw : w ∈ W.outCollar '' {q | q.1.1 0 < 1}
  · obtain ⟨⟨t, x⟩, -, rfl⟩ := hw
    rw [hσ]
    have h := mem_connectedComponent_map (f := fun s : ℝ => W.outCollar (halfLineMk s, x))
      (W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        (continuous_halfLineMk.prodMk continuous_const))
      (a := halfLineCoord (σ t)) (b := halfLineCoord t)
      (PreconnectedSpace.connectedComponent_eq_univ (halfLineCoord t) ▸ mem_univ _)
    rwa [halfLineMk_coord, halfLineMk_coord] at h
  · rw [hoff w hw]
    exact mem_connectedComponent

namespace GluingData

variable (G : GluingData)

/-- A 2-morphism of weight zero over a mapping cylinder has a representative of weight zero over
that mapping cylinder. -/
theorem exists_rep_cyl (f g : CSig.Hom A B) (p : CollarDiffeo f.bordism g.bordism) :
    ∃ y : TwoHom f g, TwoClass.mk y = G.operations.cyl f g p ∧ y.bounding.HasZeroSignature ∧
      (Class.mk y.bordism).IsMappingCylinder p := by
  obtain ⟨y, hy, hz⟩ := G.operations.hasZeroSignature_lift f g (Class.ofDiffeo p)
  refine ⟨y, hy, hz, ?_⟩
  rw [show Class.mk y.bordism = Class.ofDiffeo p from
    (congrArg TwoClass.bordismClass hy).trans (G.operations.bordismClass_lift f g _)]
  exact Oriented.CobBicat.isMappingCylinder_ofDiffeo p

/-- An identity has a representative of weight zero over the cylinder. -/
theorem exists_rep_idCell (f : CSig.Hom A B) :
    ∃ y : TwoHom f f, TwoClass.mk y = G.operations.idCell f ∧ y.bounding.HasZeroSignature ∧
      (Class.mk y.bordism).IsMappingCylinder id :=
  G.exists_rep_cyl f f (CollarDiffeo.refl f.bordism)

/-- **Vertical composition is associative.** -/
theorem vcomp_assoc (hL : IsLocal) {f g h k : CSig.Hom A B} (a : TwoClass f g)
    (b : TwoClass g h) (c : TwoClass h k) :
    G.operations.vcomp (G.operations.vcomp a b) c =
      G.operations.vcomp a (G.operations.vcomp b c) := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep a
  obtain ⟨y, rfl⟩ := Quot.exists_rep b
  obtain ⟨v, rfl⟩ := Quot.exists_rep c
  obtain ⟨xy, _, _, _, _, hxy⟩ := G.exists_stacked x y
  obtain ⟨l, _, _, _, _, hl⟩ := G.exists_stacked xy v
  obtain ⟨yv, _, _, _, _, hyv⟩ := G.exists_stacked y v
  obtain ⟨r, _, _, _, _, hr⟩ := G.exists_stacked x yv
  show G.operations.vcomp (G.operations.vcomp (TwoClass.mk x) (TwoClass.mk y)) (TwoClass.mk v) =
    G.operations.vcomp (TwoClass.mk x) (G.operations.vcomp (TwoClass.mk y) (TwoClass.mk v))
  rw [G.vcomp_mk hL hxy, G.vcomp_mk hL hl, G.vcomp_mk hL hyv, G.vcomp_mk hL hr]
  exact stacked_assoc (hL.determine A B) hxy hl hyv hr

/-- **Identities are left units of vertical composition.** -/
theorem id_vcomp (hL : IsLocal) (hN : IsNeutral) {f g : CSig.Hom A B} (a : TwoClass f g) :
    G.operations.vcomp (G.operations.idCell f) a = a := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep a
  show G.operations.vcomp _ (TwoClass.mk x) = TwoClass.mk x
  obtain ⟨y, hy, hy0, hyc⟩ := G.exists_rep_idCell f
  obtain ⟨z, j₁, j₂, i₁, i₂, hz⟩ := G.exists_stacked y x
  rw [← hy, G.vcomp_mk hL hz]
  obtain ⟨hν, -, hcov⟩ := segments_of_isMappingCylinder y hyc
  refine mk_eq_mk_of_pieceMap (hL.determine A B)
    (hN.stacked_right hz ((extendsOverBounding_id f).isGood hyc).1 hy0) (Transports.refl x)
    (IsPieceMap.vertical_right hz.1 (μ := id)
      (fun t => connectedComponent_eq (hν t) ▸ mem_connectedComponent) hcov)
    (IsPieceMap.refl _) (fun _ => mem_connectedComponent) (fun _ => mem_connectedComponent) ?_
  rw [← G.vcomp_mk hL hz, hy, G.operations.bordismClass_vcomp,
    G.operations.bordismClass_idCell, Class.id_vcomp]

/-- **Identities are right units of vertical composition.** -/
theorem vcomp_id (hL : IsLocal) (hN : IsNeutral) {f g : CSig.Hom A B} (a : TwoClass f g) :
    G.operations.vcomp a (G.operations.idCell g) = a := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep a
  show G.operations.vcomp (TwoClass.mk x) _ = TwoClass.mk x
  obtain ⟨y, hy, hy0, hyc⟩ := G.exists_rep_idCell g
  obtain ⟨z, j₁, j₂, i₁, i₂, hz⟩ := G.exists_stacked x y
  rw [← hy, G.vcomp_mk hL hz]
  obtain ⟨hν, hcov, -⟩ := segments_of_isMappingCylinder y hyc
  refine mk_eq_mk_of_pieceMap (hL.determine A B)
    (hN.stacked_left hz ((extendsOverBounding_id g).isGood hyc).2 hy0) (Transports.refl x)
    (IsPieceMap.vertical_left hz.1 (ν := id) hν hcov)
    (IsPieceMap.refl _) (fun _ => mem_connectedComponent) (fun _ => mem_connectedComponent) ?_
  rw [← G.vcomp_mk hL hz, hy, G.operations.bordismClass_vcomp,
    G.operations.bordismClass_idCell, Class.vcomp_id]

/-- **The left unitor is natural.** -/
theorem hcomp_leftUnit (hL : IsLocal) (hN : IsNeutral) {f g : CSig.Hom A B}
    (hf : ExtendsOverBounding (f := (G.compData (G.idData A).toHom f).toHom) (g := f)
      (leftUnitDiffeo f.bordism 1 one_pos))
    (hg : ExtendsOverBounding (f := (G.compData (G.idData A).toHom g).toHom) (g := g)
      (leftUnitDiffeo g.bordism 1 one_pos))
    (a : TwoClass f g) :
    G.operations.vcomp (G.operations.hcomp (G.operations.idCell (G.idData A).toHom) a)
        (G.operations.leftHom g) = G.operations.vcomp (G.operations.leftHom f) a := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep a
  show G.operations.vcomp (G.operations.hcomp _ (TwoClass.mk x)) _ =
    G.operations.vcomp _ (TwoClass.mk x)
  obtain ⟨e, he, he0, hec⟩ := G.exists_rep_idCell (G.idData A).toHom
  obtain ⟨u, hu, hu0, huc⟩ := G.exists_rep_cyl
    (G.compData (G.idData A).toHom g).toHom g (leftUnitDiffeo g.bordism 1 one_pos)
  obtain ⟨v, hv, hv0, hvc⟩ := G.exists_rep_cyl
    (G.compData (G.idData A).toHom f).toHom f (leftUnitDiffeo f.bordism 1 one_pos)
  obtain ⟨w, _, _, _, _, hw⟩ := G.exists_horizontal e x
  obtain ⟨z, _, _, _, _, hz⟩ := G.exists_stacked w u
  obtain ⟨z', _, _, _, _, hz'⟩ := G.exists_stacked v x
  obtain ⟨hu₁, hu₂, -⟩ := segments_of_isMappingCylinder u huc
  obtain ⟨hv₁, -, hv₃⟩ := segments_of_isMappingCylinder v hvc
  show G.operations.vcomp
      (G.operations.hcomp (G.operations.idCell (G.idData A).toHom) (TwoClass.mk x))
      (G.operations.cyl (G.compData (G.idData A).toHom g).toHom g
        (leftUnitDiffeo g.bordism 1 one_pos)) =
    G.operations.vcomp (G.operations.cyl (G.compData (G.idData A).toHom f).toHom f
      (leftUnitDiffeo f.bordism 1 one_pos)) (TwoClass.mk x)
  have hclass : (TwoClass.mk z).bordismClass = (TwoClass.mk z').bordismClass := by
    rw [← G.vcomp_mk hL hz, ← G.hcomp_mk hL hw, ← G.vcomp_mk hL hz', he, hu, hv]
    refine (G.operations.bordismClass_vcomp _ _).trans ((congrArg₂ Class.vcomp
      ((G.operations.bordismClass_hcomp _ _).trans
        (congrArg (Class.hglue · _) (G.operations.bordismClass_idCell _)))
      (G.operations.bordismClass_cyl _ _ _)).trans ?_)
    refine (Class.hcomp_id_vcomp_leftUnitDiffeo _ one_pos).trans ?_
    exact (congrArg (Class.vcomp · _) (G.operations.bordismClass_cyl
      (G.compData (G.idData A).toHom f).toHom f
      (leftUnitDiffeo f.bordism 1 one_pos)).symm).trans
      (G.operations.bordismClass_vcomp _ (TwoClass.mk x)).symm
  rw [← he, ← hu, ← hv, G.hcomp_mk hL hw]
  refine (G.vcomp_mk hL hz).trans (Eq.trans ?_ (G.vcomp_mk hL hz').symm)
  refine mk_eq_mk_of_pieceMap (hL.determine A B)
    ((hN.horizontal_right hw (G.isProductOver_idData A) hec he0).trans
      (hN.stacked_left hz (hg.isGood huc).2 hu0))
    (hN.stacked_right hz' (hf.isGood hvc).1 hv0)
    ((IsPieceMap.horizontal_right hw.bordism (sides_of_isMappingCylinder e hec).2).comp
      (IsPieceMap.vertical_left hz.1 hu₁ hu₂))
    (IsPieceMap.vertical_right hz'.1 (μ := (leftUnitDiffeo f.bordism 1 one_pos).symm)
      (fun t => ?_) hv₃) (fun s => ?_) (fun t => ?_) hclass
  · have h := hv₁ ((leftUnitDiffeo f.bordism 1 one_pos).symm t)
    rw [show (leftUnitDiffeo f.bordism 1 one_pos)
        ((leftUnitDiffeo f.bordism 1 one_pos).symm t) = t from
      (leftUnitDiffeo f.bordism 1 one_pos).toDiffeomorph.apply_symm_apply t] at h
    exact connectedComponent_eq h ▸ mem_connectedComponent
  · have h := mem_connectedComponent_map
      (leftUnitDiffeo f.bordism 1 one_pos).toDiffeomorph.symm.continuous
      (leftUnitDiffeo_glueR_mem f.bordism s)
    rw [(leftUnitDiffeo f.bordism 1 one_pos).toDiffeomorph.symm_apply_apply] at h
    exact connectedComponent_eq h ▸ mem_connectedComponent
  · exact connectedComponent_eq (leftUnitDiffeo_glueR_mem g.bordism t) ▸ mem_connectedComponent

/-- **The right unitor is natural.** -/
theorem hcomp_rightUnit (hL : IsLocal) (hN : IsNeutral) {f g : CSig.Hom A B}
    (hf : ExtendsOverBounding (f := (G.compData f (G.idData B).toHom).toHom) (g := f)
      (rightUnitDiffeo f.bordism 1 one_pos))
    (hg : ExtendsOverBounding (f := (G.compData g (G.idData B).toHom).toHom) (g := g)
      (rightUnitDiffeo g.bordism 1 one_pos))
    (a : TwoClass f g) :
    G.operations.vcomp (G.operations.hcomp a (G.operations.idCell (G.idData B).toHom))
        (G.operations.rightHom g) = G.operations.vcomp (G.operations.rightHom f) a := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep a
  show G.operations.vcomp (G.operations.hcomp (TwoClass.mk x) _) _ =
    G.operations.vcomp _ (TwoClass.mk x)
  obtain ⟨e, he, he0, hec⟩ := G.exists_rep_idCell (G.idData B).toHom
  obtain ⟨u, hu, hu0, huc⟩ := G.exists_rep_cyl
    (G.compData g (G.idData B).toHom).toHom g (rightUnitDiffeo g.bordism 1 one_pos)
  obtain ⟨v, hv, hv0, hvc⟩ := G.exists_rep_cyl
    (G.compData f (G.idData B).toHom).toHom f (rightUnitDiffeo f.bordism 1 one_pos)
  obtain ⟨w, _, _, _, _, hw⟩ := G.exists_horizontal x e
  obtain ⟨z, _, _, _, _, hz⟩ := G.exists_stacked w u
  obtain ⟨z', _, _, _, _, hz'⟩ := G.exists_stacked v x
  obtain ⟨hu₁, hu₂, -⟩ := segments_of_isMappingCylinder u huc
  obtain ⟨hv₁, -, hv₃⟩ := segments_of_isMappingCylinder v hvc
  show G.operations.vcomp
      (G.operations.hcomp (TwoClass.mk x) (G.operations.idCell (G.idData B).toHom))
      (G.operations.cyl (G.compData g (G.idData B).toHom).toHom g
        (rightUnitDiffeo g.bordism 1 one_pos)) =
    G.operations.vcomp (G.operations.cyl (G.compData f (G.idData B).toHom).toHom f
      (rightUnitDiffeo f.bordism 1 one_pos)) (TwoClass.mk x)
  have hclass : (TwoClass.mk z).bordismClass = (TwoClass.mk z').bordismClass := by
    rw [← G.vcomp_mk hL hz, ← G.hcomp_mk hL hw, ← G.vcomp_mk hL hz', he, hu, hv]
    refine (G.operations.bordismClass_vcomp _ _).trans ((congrArg₂ Class.vcomp
      ((G.operations.bordismClass_hcomp _ _).trans
        (congrArg (Class.hglue _) (G.operations.bordismClass_idCell _)))
      (G.operations.bordismClass_cyl _ _ _)).trans ?_)
    refine (Class.hcomp_id_vcomp_rightUnitDiffeo _ one_pos).trans ?_
    exact (congrArg (Class.vcomp · _) (G.operations.bordismClass_cyl
      (G.compData f (G.idData B).toHom).toHom f
      (rightUnitDiffeo f.bordism 1 one_pos)).symm).trans
      (G.operations.bordismClass_vcomp _ (TwoClass.mk x)).symm
  rw [← he, ← hu, ← hv, G.hcomp_mk hL hw]
  refine (G.vcomp_mk hL hz).trans (Eq.trans ?_ (G.vcomp_mk hL hz').symm)
  refine mk_eq_mk_of_pieceMap (hL.determine A B)
    ((hN.horizontal_left hw (G.isProductOver_idData B) hec he0).trans
      (hN.stacked_left hz (hg.isGood huc).2 hu0))
    (hN.stacked_right hz' (hf.isGood hvc).1 hv0)
    ((IsPieceMap.horizontal_left hw.bordism (sides_of_isMappingCylinder e hec).1).comp
      (IsPieceMap.vertical_left hz.1 hu₁ hu₂))
    (IsPieceMap.vertical_right hz'.1 (μ := (rightUnitDiffeo f.bordism 1 one_pos).symm)
      (fun t => ?_) hv₃) (fun s => ?_) (fun t => ?_) hclass
  · have h := hv₁ ((rightUnitDiffeo f.bordism 1 one_pos).symm t)
    rw [show (rightUnitDiffeo f.bordism 1 one_pos)
        ((rightUnitDiffeo f.bordism 1 one_pos).symm t) = t from
      (rightUnitDiffeo f.bordism 1 one_pos).toDiffeomorph.apply_symm_apply t] at h
    exact connectedComponent_eq h ▸ mem_connectedComponent
  · have h := mem_connectedComponent_map
      (rightUnitDiffeo f.bordism 1 one_pos).toDiffeomorph.symm.continuous
      (rightUnitDiffeo_glueL_mem f.bordism s)
    rw [(rightUnitDiffeo f.bordism 1 one_pos).toDiffeomorph.symm_apply_apply] at h
    exact connectedComponent_eq h ▸ mem_connectedComponent
  · exact connectedComponent_eq (rightUnitDiffeo_glueL_mem g.bordism t) ▸ mem_connectedComponent

end GluingData

end BordismPresentation.Signature

end
