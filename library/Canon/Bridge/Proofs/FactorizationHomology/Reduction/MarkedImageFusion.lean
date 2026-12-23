/-
Families over a surface with one mark, seen on first-marked families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedWriteUniversal

/-!
# Detection at families over a surface with one mark

A family whose members all go into a small surface with one mark fuses onto the union of their
images, again a small surface with one mark.  By the universality of the value there, an
isomorphism of functors of several variables out of the value at the family, given on the
first-marked families over it, comes from exactly one isomorphism of the functors.

* `Bridge.exists_imageFusion`: the fusion onto the images.
* `Bridge.existsUnique_iso_of_fusion`: detection at the source of a fusion.
* `Bridge.existsUnique_iso_of_firstMarked`: detection at a family.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor PrTensor PrTensor.PrOp.Fam MarkedPointSurface

/-- **The fusion onto the images**: a family all of whose members go into a small surface with one
mark fuses onto a small surface with one mark over it. -/
theorem exists_imageFusion {X : coveringClass.{w + 1}.Wide} {M : CoveredSurface.{w + 1}}
    (f : X ⟶ coveredSingle.obj M)
    (hf : ∀ i, OperadicNerve.Fam.Hom.index f.1 i = some (0 : Fin 1))
    [Small.{w} M.marked.surface] {q : M.marked.surface} (hq : M.marked.marks = {q}) :
    ∃ (N : CoveredSurface.{w + 1}) (c : X ⟶ coveredSingle.obj N) (e : N ⟶ M),
      c ≫ coveredSingle.map e = f ∧ IsFusion c.1 ∧ Small.{w} N.marked.surface ∧
        ∃ p, N.marked.marks = {p} := by
  obtain ⟨U, hU, c, -, hc, hw⟩ := exists_markedUnionHom f
  refine ⟨restrictMarked M U, c, inclMarked M U hU, hw, ⟨fun i => ⟨(0 : Fin 1), ?_⟩, fun j y => ?_⟩,
    Surface.small_of_hom (inclMarked M U hU).1.1,
    exists_marks_eq_singleton (inclMarked M U hU) hq⟩
  · exact ((index_comp_coveredSingle c (inclMarked M U hU) i).symm.trans
      (congrArg (fun F => OperadicNerve.Fam.Hom.index F.1 i) hw)).trans (hf i)
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨i, x, hx⟩ := hc.exists_eq y
    exact ⟨i.1, i.2, x, hx⟩

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k} {T : Pr.{w, w, w + 1} k}
  {hId : ∀ X Y : coveringClass.{w + 1}.Wide, Continuous fun f : X ⟶ Y => (𝟭 _).map f}
  {X : {_X : coveringClass.{w + 1}.Wide // True}}

/-- The values of the maps from first-marked families with a functor out of the value at their
target. -/
abbrev firstMarkedLegs (hId : ∀ X Y : coveringClass.{w + 1}.Wide,
      Continuous fun f : X ⟶ Y => (𝟭 _).map f)
    (G : (markedReading 𝔾).obj X ⥤ (PrOp.Fam.single T).total) :
    ((markedReading 𝔾).comap (hC := coveringClass.continuous_comp) (𝟭 _) hId
      (P := IsFirstMarkedFamily) fun _ _ => trivial).SliceCocone X.1 (PrOp.Fam.single T).total :=
  PathCocone.postcompCocone (PathCocone.comapCocone (𝟭 _) hId (fun _ _ => trivial)
    ((markedReading 𝔾).tautSliceCocone X)) G

variable {N : CoveredSurface.{w + 1}} {c : X.1 ⟶ coveredSingle.obj N}

/-- The lift of a fused family over the target of a fusion to its source. -/
theorem exists_fuseLift (hc : IsFusion c.1)
    (K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}) (f : K.1 ⟶ N) :
    ∃ l : (markedFusionSystem.src K).1 ⟶ X.1,
      l ≫ c = markedFusionSystem.fuse K ≫ coveredSingle.map f := by
  obtain ⟨l, hl, -⟩ := hc.existsUnique_comp_eq
    (markedFusionSystem.fuse K ≫ coveredSingle.map f).1
    (markedFusionSystem.src K).2.connectedSpace
  exact ⟨⟨l, coversMarks_of_comp_of_exists_index hc.exists_index
    (hl.symm ▸ (markedFusionSystem.fuse K ≫ coveredSingle.map f).2)⟩, FamClass.wide_ext hl⟩

/-- The functor of a fusion. -/
abbrev fusionFunctor (c : X.1 ⟶ coveredSingle.obj N) :
    (markedReading 𝔾).obj X ⥤ (markedReading 𝔾).obj ⟨coveredSingle.obj N, trivial⟩ :=
  ((markedReading 𝔾).map X ⟨coveredSingle.obj N, trivial⟩).obj ⟨c⟩

/-- The values of the maps from unions of marked discs with one mark with a functor out of the
value at their target. -/
abbrev oneMarkedLegs
    (Φ : (markedReading 𝔾).obj ⟨coveredSingle.obj N, trivial⟩ ⥤ (PrOp.Fam.single T).total) :
    ((markedReading 𝔾).comap (hC := CoveredSurface.continuous_comp) coveredSingle
      continuous_coveredSingle_map (P := IsOneMarkedDiscs) fun _ _ => trivial).SliceCocone N
        (PrOp.Fam.single T).total :=
  PathCocone.postcompCocone (PathCocone.comapCocone coveredSingle continuous_coveredSingle_map
    (fun _ _ => trivial) ((markedReading 𝔾).tautSliceCocone ⟨coveredSingle.obj N, trivial⟩)) Φ

/-- A map of functors gives one of their values at first-marked families. -/
def firstMarkedLegsMap {G G' : (markedReading 𝔾).obj X ⥤ (PrOp.Fam.single T).total} (t : G ⟶ G') :
    firstMarkedLegs hId G ⟶ firstMarkedLegs hId G' :=
  { app := fun _ _ => Functor.whiskerLeft _ t
    comm := fun {_ _} _ _ _ _ => NatTrans.ext (funext fun _ => (congrArg (_ ≫ ·)
      (Category.comp_id _)).trans ((t.naturality _).symm.trans
        (congrArg (· ≫ _) (Category.comp_id _).symm))) }

/-- An isomorphism of functors gives one of their values at first-marked families. -/
def firstMarkedLegsIso {G G' : (markedReading 𝔾).obj X ⥤ (PrOp.Fam.single T).total} (i : G ≅ G') :
    firstMarkedLegs hId G ≅ firstMarkedLegs hId G' where
  hom := firstMarkedLegsMap i.hom
  inv := firstMarkedLegsMap i.inv
  hom_inv_id := SliceCocone.hom_ext fun D a => NatTrans.ext (funext fun y =>
    i.hom_inv_id_app
      ((((markedReading 𝔾).map (comapObj (𝟭 _) (fun _ _ => trivial) D) X).obj ⟨a⟩).obj y))
  inv_hom_id := SliceCocone.hom_ext fun D a => NatTrans.ext (funext fun y =>
    i.inv_hom_id_app
      ((((markedReading 𝔾).map (comapObj (𝟭 _) (fun _ _ => trivial) D) X).obj ⟨a⟩).obj y))

/-- A map on first-marked families over the source of a fusion gives one on the unions of marked
discs with one mark over the target, with the values of the lifts. -/
theorem exists_fusedHom (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾) (hc : IsFusion c.1)
    {l : ∀ (K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}), (K.1 ⟶ N) →
      ((markedFusionSystem.src K).1 ⟶ X.1)}
    (hl : ∀ K f, l K f ≫ c = markedFusionSystem.fuse K ≫ coveredSingle.map f)
    {Φ Φ' : (markedReading 𝔾).obj ⟨coveredSingle.obj N, trivial⟩ ⥤ (PrOp.Fam.single T).total}
    (hΦ : IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ)
    (hΦ' : IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ')
    (u : firstMarkedLegs hId (fusionFunctor c ⋙ Φ) ⟶ firstMarkedLegs hId (fusionFunctor c ⋙ Φ')) :
    ∃ m : oneMarkedLegs Φ ⟶ oneMarkedLegs Φ',
      ∀ K f x,
        let σ := ((markedReading 𝔾).squareIso
          (X := comapObj (𝟭 _) (fun _ _ => trivial) (markedFusionSystem.src K)) (X' := X)
          (Y := comapObj coveredSingle (fun _ _ => trivial) K)
          (Y' := ⟨coveredSingle.obj N, trivial⟩) (l K f) c (markedFusionSystem.fuse K)
          (coveredSingle.map f) (hl K f)).app x
        (m.app K f).app ((markedFusionSystem.fuseMap (markedReading 𝔾) (fun _ _ => trivial)
            (fun _ _ => trivial) K).obj x) =
          Φ.map σ.inv ≫ (u.app (markedFusionSystem.src K) (l K f)).app x ≫ Φ'.map σ.hom := by
  let sq (K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}) (f : K.1 ⟶ N) :=
    (markedReading 𝔾).squareIso
      (X := comapObj (𝟭 _) (fun _ _ => trivial) (markedFusionSystem.src K)) (X' := X)
      (Y := comapObj coveredSingle (fun _ _ => trivial) K)
      (Y' := ⟨coveredSingle.obj N, trivial⟩) (l K f) c (markedFusionSystem.fuse K)
      (coveredSingle.map f) (hl K f)
  let η (K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}) (f : K.1 ⟶ N) :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (sq K f).inv Φ ≫
      (Functor.associator _ _ _).hom ≫ u.app (markedFusionSystem.src K) (l K f) ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (sq K f).hom Φ' ≫
          (Functor.associator _ _ _).hom
  have hη : ∀ K f x, (η K f).app x = Φ.map ((sq K f).inv.app x) ≫
      (u.app (markedFusionSystem.src K) (l K f)).app x ≫ Φ'.map ((sq K f).hom.app x) :=
    fun K f x => ends _ _ _
  obtain ⟨m, hm⟩ := markedFusionSystem.exists_hom (markedReading 𝔾) continuous_coveredSingle_map
    (fun _ _ => trivial) (fun _ _ => trivial)
    (Good := fun K => IsUnaryLeg 𝔾 T (comapObj coveredSingle (fun _ _ => trivial) K))
    (fun K {_ _} => bijective_fuseMap hG K) (fun {_ _} a {_} => isUnaryLeg_comp h a)
    (G := oneMarkedLegs Φ)
    (G' := oneMarkedLegs Φ')
    (fun K f => isUnaryLeg_comp h f hΦ) (fun K f => isUnaryLeg_comp h f hΦ') η
    fun {K K'} a f' f w x => by
      have hlift : markedFusionSystem.lift a ≫ l K' f' = l K f :=
        FamClass.wide_ext (injective_postcomp hc.exists_index
          (fun i => ((markedFusionSystem.src K).2.connectedSpace i).toNonempty)
          (congrArg Subtype.val (a₁ := (markedFusionSystem.lift a ≫ l K' f') ≫ c)
            (a₂ := l K f ≫ c) (by
              rw [Category.assoc, hl, hl, markedFusionSystem.lift_comp_map w])))
      have hw : coveredSingle.map a ≫ coveredSingle.map f' = coveredSingle.map f :=
        (coveredSingle.map_comp a f').symm.trans (congrArg coveredSingle.map w)
      have key := (markedReading 𝔾).squareIso_comp
        (X := comapObj (𝟭 _) (fun _ _ => trivial) (markedFusionSystem.src K))
        (Y := comapObj (𝟭 _) (fun _ _ => trivial) (markedFusionSystem.src K'))
        (Z := X) (X' := comapObj coveredSingle (fun _ _ => trivial) K)
        (Y' := comapObj coveredSingle (fun _ _ => trivial) K')
        (Z' := ⟨coveredSingle.obj N, trivial⟩) (markedFusionSystem.fuse K)
        (markedFusionSystem.lift a) (coveredSingle.map a) (markedFusionSystem.fuse K') (l K' f')
        (coveredSingle.map f') c (l K f) (coveredSingle.map f) (markedFusionSystem.lift_comp a)
        (hl K' f') hlift hw (hl K f) x
      have hu := NatTrans.congr_app (u.comm (D := markedFusionSystem.src K)
        (D' := markedFusionSystem.src K') (markedFusionSystem.lift a) (l K' f') (l K f) hlift) x
      exact chain Φ Φ' ((sq K f).app x) ((sq K' f').app _)
        ((((markedReading 𝔾).map (comapObj coveredSingle (fun _ _ => trivial) K')
          ⟨coveredSingle.obj N, trivial⟩).obj ⟨coveredSingle.map f'⟩).mapIso _) key hu (hη K f x)
        (hη K' f' _)
  exact ⟨m, fun K f x => (hm K f x).trans (hη K f x)⟩
where
  /-- The components of a conjugate. -/
  ends {B : Type (w + 1)} [Category.{w} B] {a b b' d : B} (p : a ⟶ b) (q : b ⟶ b') (r : b' ⟶ d) :
      𝟙 _ ≫ p ≫ 𝟙 _ ≫ q ≫ 𝟙 _ ≫ r ≫ 𝟙 _ = p ≫ q ≫ r := by
    simp
  /-- The equation at lifted fusions. -/
  chain {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (Φ Φ' : A ⥤ B) {a b c d e : A}
      (i : a ≅ b) (j : c ≅ d) {p : b ⟶ e} (r : d ≅ e) {q : a ⟶ c}
      {U : Φ.obj a ⟶ Φ'.obj a} {U' : Φ.obj c ⟶ Φ'.obj c} {x : Φ.obj b ⟶ Φ'.obj b}
      {x' : Φ.obj d ⟶ Φ'.obj d} (key : q ≫ j.hom ≫ r.hom = i.hom ≫ p)
      (hu : U ≫ Φ'.map q ≫ 𝟙 _ = (Φ.map q ≫ 𝟙 _) ≫ U')
      (hx : x = Φ.map i.inv ≫ U ≫ Φ'.map i.hom) (hx' : x' = Φ.map j.inv ≫ U' ≫ Φ'.map j.hom) :
      x ≫ (Φ'.map p ≫ 𝟙 _) ≫ Φ'.map r.inv = (Φ.map p ≫ 𝟙 _) ≫ Φ.map r.inv ≫ x' := by
    subst hx hx'
    simp only [Category.comp_id] at hu ⊢
    have k₁ : i.hom ≫ p ≫ r.inv = q ≫ j.hom := by
      rw [← reassoc_of% key, Iso.hom_inv_id, Category.comp_id]
    have k₂ : p ≫ r.inv ≫ j.inv = i.inv ≫ q := by
      rw [Iso.eq_inv_comp, reassoc_of% k₁, Iso.hom_inv_id, Category.comp_id]
    rw [← Functor.map_comp_assoc Φ r.inv, ← Functor.map_comp_assoc Φ p, k₂, Category.assoc,
      Category.assoc, ← Functor.map_comp, ← Functor.map_comp, k₁, Functor.map_comp,
      reassoc_of% hu, Functor.map_comp_assoc]

/-- The maps of first-marked families into the source of a fusion factor through the lifts. -/
theorem exists_factor_fuseLift (hc : IsFusion c.1) {p : N.marked.surface}
    (hp : N.marked.marks = {p})
    {l : ∀ (K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}), (K.1 ⟶ N) →
      ((markedFusionSystem.src K).1 ⟶ X.1)}
    (hl : ∀ K f, l K f ≫ c = markedFusionSystem.fuse K ≫ coveredSingle.map f)
    (D : {D : coveringClass.{w + 1}.Wide // IsFirstMarkedFamily D}) (a : D.1 ⟶ X.1) :
    ∃ (K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}) (e : K.1 ⟶ N)
      (l₁ : D.1 ⟶ (markedFusionSystem.src K).1), l₁ ≫ l K e = a := by
  have hD : IsOneMarkedDiscs ((markedUnionSystem N).union ⟨D.1, D.2.isDiskUnion⟩ (a ≫ c)).1.1 :=
    isOneMarkedDiscs_of_hom ((markedUnionSystem N).union ⟨D.1, D.2.isDiskUnion⟩ (a ≫ c)).1.2
      ((markedUnionSystem N).union ⟨D.1, D.2.isDiskUnion⟩ (a ≫ c)).2 hp
  let K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K} :=
    ⟨((markedUnionSystem N).union ⟨D.1, D.2.isDiskUnion⟩ (a ≫ c)).1.1, hD⟩
  let e : K.1 ⟶ N := ((markedUnionSystem N).union ⟨D.1, D.2.isDiskUnion⟩ (a ≫ c)).2
  let t₀ : D.1 ⟶ coveredSingle.obj K.1 :=
    (markedUnionSystem N).toUnion ⟨D.1, D.2.isDiskUnion⟩ (a ≫ c)
  obtain ⟨l₀, hl₀, -⟩ := (isFusion_fuse K).existsUnique_comp_eq t₀.1 D.2.connectedSpace
  let l₁ : D.1 ⟶ (markedFusionSystem.src K).1 :=
    ⟨l₀, coversMarks_of_comp_of_exists_index (isFusion_fuse K).exists_index (hl₀.symm ▸ t₀.2)⟩
  have hl₁ : l₁ ≫ markedFusionSystem.fuse K = t₀ := FamClass.wide_ext hl₀
  have hw : l₁ ≫ l K e = a := FamClass.wide_ext (injective_postcomp hc.exists_index
    (fun i => (D.2.connectedSpace i).toNonempty)
    (congrArg Subtype.val (a₁ := (l₁ ≫ l K e) ≫ c) (a₂ := a ≫ c) (by
      rw [Category.assoc, hl, ← Category.assoc, hl₁]
      exact (markedUnionSystem N).toUnion_comp _ _)))
  exact ⟨K, e, l₁, hw⟩

/-- Maps of values at unions of marked discs with one mark are determined at the fusions. -/
theorem oneMarkedLegs_hom_ext (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
    {Φ Φ' : (markedReading 𝔾).obj ⟨coveredSingle.obj N, trivial⟩ ⥤ (PrOp.Fam.single T).total}
    (hΦ : IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ)
    (hΦ' : IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ')
    {η η' : oneMarkedLegs Φ ⟶ oneMarkedLegs Φ'}
    (e : ∀ K f x, (η.app K f).app ((markedFusionSystem.fuseMap (markedReading 𝔾)
        (fun _ _ => trivial) (fun _ _ => trivial) K).obj x) =
      (η'.app K f).app ((markedFusionSystem.fuseMap (markedReading 𝔾) (fun _ _ => trivial)
        (fun _ _ => trivial) K).obj x)) : η = η' :=
  SliceCocone.hom_ext fun K f =>
    (bijective_fuseMap hG K (isUnaryLeg_comp h f hΦ) (isUnaryLeg_comp h f hΦ')).1
      (a₁ := η.app K f) (a₂ := η'.app K f) (NatTrans.ext (funext fun x => e K f x))

/-- An isomorphism on first-marked families over the source of a fusion gives one of cocones on
the unions of marked discs over the target, with the values of the lifts. -/
theorem exists_fusedIso (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾) (hc : IsFusion c.1)
    {p : N.marked.surface} (hp : N.marked.marks = {p})
    {l : ∀ (K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}), (K.1 ⟶ N) →
      ((markedFusionSystem.src K).1 ⟶ X.1)}
    (hl : ∀ K f, l K f ≫ c = markedFusionSystem.fuse K ≫ coveredSingle.map f)
    {Φ Φ' : (markedReading 𝔾).obj ⟨coveredSingle.obj N, trivial⟩ ⥤ (PrOp.Fam.single T).total}
    (hΦ : IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ)
    (hΦ' : IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ')
    (u : firstMarkedLegs hId (fusionFunctor c ⋙ Φ) ≅
      firstMarkedLegs hId (fusionFunctor c ⋙ Φ')) :
    ∃ ε : (coveredTaut 𝔾 N).postcomp Φ ≅ (coveredTaut 𝔾 N).postcomp Φ',
      ∀ (K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}) (f : K.1 ⟶ N) x,
        let σ := ((markedReading 𝔾).squareIso
          (X := comapObj (𝟭 _) (fun _ _ => trivial) (markedFusionSystem.src K)) (X' := X)
          (Y := comapObj coveredSingle (fun _ _ => trivial) K)
          (Y' := ⟨coveredSingle.obj N, trivial⟩) (l K f) c (markedFusionSystem.fuse K)
          (coveredSingle.map f) (hl K f)).app x
        (ε.hom.hom.app ⟨K.1, K.2.1⟩ f).app ((markedFusionSystem.fuseMap (markedReading 𝔾)
            (fun _ _ => trivial) (fun _ _ => trivial) K).obj x) =
          Φ.map σ.inv ≫ (u.hom.app (markedFusionSystem.src K) (l K f)).app x ≫ Φ'.map σ.hom := by
  obtain ⟨m, hm⟩ := exists_fusedHom h hG hc hl hΦ hΦ' u.hom
  obtain ⟨m', hm'⟩ := exists_fusedHom h hG hc hl hΦ' hΦ u.inv
  have h₁ : ∀ D : {D : CoveredSurface.{w + 1} // IsMarkedDiscs D}, (D.1 ⟶ N) →
      IsOneMarkedDiscs D.1 := fun D f => isOneMarkedDiscs_of_hom D.2 f hp
  have e₁ : m ≫ m' = 𝟙 _ := oneMarkedLegs_hom_ext h hG hΦ hΦ fun K f x => by
    refine ((congrArg₂ (· ≫ ·) (hm K f x) (hm' K f x))).trans ?_
    exact conj_inv Φ Φ' _ (NatTrans.congr_app
      (congrArg (fun t => SliceCocone.Hom.app t (markedFusionSystem.src K) (l K f))
        u.hom_inv_id) x)
  have e₂ : m' ≫ m = 𝟙 _ := oneMarkedLegs_hom_ext h hG hΦ' hΦ' fun K f x => by
    refine ((congrArg₂ (· ≫ ·) (hm' K f x) (hm K f x))).trans ?_
    exact conj_inv Φ' Φ _ (NatTrans.congr_app
      (congrArg (fun t => SliceCocone.Hom.app t (markedFusionSystem.src K) (l K f))
        u.inv_hom_id) x)
  let eS : ((coveredTaut 𝔾 N).postcomp Φ).cocone ≅ ((coveredTaut 𝔾 N).postcomp Φ').cocone :=
    { hom := { app := fun D f => m.app ⟨D.1, h₁ D f⟩ f
               comm := fun {D D'} a f' f w =>
                m.comm (D := ⟨D.1, h₁ D f⟩) (D' := ⟨D'.1, h₁ D' f'⟩) a f' f w }
      inv := { app := fun D f => m'.app ⟨D.1, h₁ D f⟩ f
               comm := fun {D D'} a f' f w =>
                m'.comm (D := ⟨D.1, h₁ D f⟩) (D' := ⟨D'.1, h₁ D' f'⟩) a f' f w }
      hom_inv_id := SliceCocone.hom_ext fun D f =>
        congrArg (fun t => SliceCocone.Hom.app t ⟨D.1, h₁ D f⟩ f) e₁
      inv_hom_id := SliceCocone.hom_ext fun D f =>
        congrArg (fun t => SliceCocone.Hom.app t ⟨D.1, h₁ D f⟩ f) e₂ }
  exact ⟨DiskFunctor.LinearStructure.pathCoconeIso (markedShrinkSystem (coveredReading 𝔾) N) eS, hm⟩
where
  /-- Conjugates of inverses are inverse. -/
  conj_inv {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (Φ Φ' : A ⥤ B) {a b : A}
      (i : a ≅ b) {U : Φ.obj a ⟶ Φ'.obj a} {U' : Φ'.obj a ⟶ Φ.obj a} (hU : U ≫ U' = 𝟙 _) :
      (Φ.map i.inv ≫ U ≫ Φ'.map i.hom) ≫ Φ'.map i.inv ≫ U' ≫ Φ.map i.hom = 𝟙 _ := by
    simp [reassoc_of% hU, ← Functor.map_comp]
/-- An isomorphism of functors after a fusion is that of one of the functors. -/
theorem exists_fusionPreimage (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
    (hc : IsFusion c.1)
    {Φ Φ' : (markedReading 𝔾).obj ⟨coveredSingle.obj N, trivial⟩ ⥤ (PrOp.Fam.single T).total}
    (hΦ : IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ)
    (hΦ' : IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ')
    (t : fusionFunctor c ⋙ Φ ≅ fusionFunctor c ⋙ Φ') :
    ∃ σ : Φ ≅ Φ', Functor.isoWhiskerLeft (fusionFunctor c) σ = t := by
  obtain ⟨g, hg, rfl⟩ := hΦ
  obtain ⟨g', hg', rfl⟩ := hΦ'
  have hB := fun (g g' : readObj (markedData 𝔾) ⟨coveredSingle.obj N, trivial⟩ ⟶ single T)
      (hi : Hom.index g = Hom.index g') =>
    (isUniversalHom_readHom hG (X := X) (Y := ⟨coveredSingle.obj N, trivial⟩) c
      hc).bijective_whiskerLeft g g' hi
  have hgg : Hom.index g = Hom.index g' := funext fun i => (hg i).trans (hg' i).symm
  obtain ⟨s, hs⟩ := (hB g g' hgg).2 t.hom
  obtain ⟨s', hs'⟩ := (hB g' g hgg.symm).2 t.inv
  simp only at hs hs'
  exact ⟨⟨s, s', (hB g g rfl).1 ((Functor.whiskerLeft_comp _ _ _).trans
      ((congrArg₂ (· ≫ ·) hs hs').trans (t.hom_inv_id.trans (Functor.whiskerLeft_id' _).symm))),
    (hB g' g' rfl).1 ((Functor.whiskerLeft_comp _ _ _).trans
      ((congrArg₂ (· ≫ ·) hs' hs).trans (t.inv_hom_id.trans (Functor.whiskerLeft_id' _).symm)))⟩,
    Iso.ext hs⟩

/-- **Detection at the source of a fusion**: over a surface with one mark where the value is
universal, an isomorphism on first-marked families over the source of a fusion onto it comes from
exactly one isomorphism of the functors. -/
theorem existsUnique_iso_of_fusion (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾) (hc : IsFusion c.1)
    (hu : (markedDiscsLinear h).IsUniversal (D := asPresentable (markedSingleValue h N))
      (markedTautCocone h N)) {p : N.marked.surface} (hp : N.marked.marks = {p})
    {Φ Φ' : (markedReading 𝔾).obj ⟨coveredSingle.obj N, trivial⟩ ⥤ (PrOp.Fam.single T).total}
    (hΦ : IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ)
    (hΦ' : IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ')
    (u : firstMarkedLegs hId (fusionFunctor c ⋙ Φ) ≅
      firstMarkedLegs hId (fusionFunctor c ⋙ Φ')) :
    ∃! θ : fusionFunctor c ⋙ Φ ≅ fusionFunctor c ⋙ Φ', ∀ D a y,
      θ.hom.app ((((markedReading 𝔾).map (comapObj (𝟭 _) (fun _ _ => trivial) D) X).obj ⟨a⟩).obj y)
        = (u.hom.app D a).app y := by
  choose l hl using exists_fuseLift hc
  obtain ⟨ε, hε⟩ := exists_fusedIso h hG hc hp hl hΦ hΦ' u
  obtain ⟨θ, hθ, huniq⟩ := existsUnique_of_coveredTaut h hu hΦ hΦ' ε
  refine ⟨Functor.isoWhiskerLeft (fusionFunctor (𝔾 := 𝔾) c) θ, fun D a y => ?_, fun t ht => ?_⟩
  · have hat : ∀ K f, ((firstMarkedLegsIso (hId := hId)
        (Functor.isoWhiskerLeft (fusionFunctor (𝔾 := 𝔾) c) θ)).hom).app
          (markedFusionSystem.src K) (l K f) = u.hom.app (markedFusionSystem.src K) (l K f) :=
      fun K f => NatTrans.ext (funext fun y =>
        anchor (Φ := Φ) (Φ' := Φ') _ (θ.hom.naturality _) ((hθ ⟨K.1, K.2.1⟩ f _).trans (hε K f y)))
    obtain ⟨K, e, l₁, hw⟩ := exists_factor_fuseLift hc hp hl D a
    have hw₁ := (firstMarkedLegsIso (hId := hId)
      (Functor.isoWhiskerLeft (fusionFunctor (𝔾 := 𝔾) c) θ)).hom.comm (D := D)
        (D' := markedFusionSystem.src K) l₁ (l K e) a hw
    have hw₂ := u.hom.comm (D := D) (D' := markedFusionSystem.src K) l₁ (l K e) a hw
    rw [hat K e] at hw₁
    exact NatTrans.congr_app ((cancel_mono _).1 (hw₁.trans hw₂.symm)) y
  · obtain ⟨σ, rfl⟩ := exists_fusionPreimage hG hc hΦ hΦ' t
    refine congrArg (Functor.isoWhiskerLeft _) (huniq σ fun D f y => ?_)
    refine NatTrans.congr_app ((bijective_fuseMap hG ⟨D.1, isOneMarkedDiscs_of_hom D.2 f hp⟩
      (isUnaryLeg_comp h f hΦ) (isUnaryLeg_comp h f hΦ')).1
        (a₁ := Functor.whiskerLeft _ σ.hom) (a₂ := ε.hom.hom.app D f)
        (NatTrans.ext (funext fun x => Eq.trans
          (anchor' (Φ := Φ) (Φ' := Φ') _ (σ.hom.naturality _) (ht _ _ x))
          (hε ⟨D.1, isOneMarkedDiscs_of_hom D.2 f hp⟩ f x).symm))) y
where
  /-- The component at the source of a square from the one at its target. -/
  anchor {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] {Φ Φ' : A ⥤ B} {a b : A}
      (i : a ≅ b) {s : Φ.obj a ⟶ Φ'.obj a} {t : Φ.obj b ⟶ Φ'.obj b} {U : Φ.obj a ⟶ Φ'.obj a}
      (hn : Φ.map i.hom ≫ t = s ≫ Φ'.map i.hom)
      (ht : t = Φ.map i.inv ≫ U ≫ Φ'.map i.hom) : s = U := by
    rw [← cancel_mono (Φ'.mapIso i).hom, Functor.mapIso_hom, ← hn, ht, ← Functor.map_comp_assoc,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  /-- The component at the target of a square from the one at its source. -/
  anchor' {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] {Φ Φ' : A ⥤ B} {a b : A}
      (i : a ≅ b) {s : Φ.obj a ⟶ Φ'.obj a} {t : Φ.obj b ⟶ Φ'.obj b} {U : Φ.obj a ⟶ Φ'.obj a}
      (hn : Φ.map i.hom ≫ t = s ≫ Φ'.map i.hom) (hs : s = U) :
      t = Φ.map i.inv ≫ U ≫ Φ'.map i.hom := by
    rw [← hs, ← hn, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]

/-- **Detection at a family**: for a factorization homology, an isomorphism of functors of several
variables on the first-marked families over a family all of whose members go into a small surface
with one mark comes from exactly one isomorphism of the functors. -/
theorem existsUnique_iso_of_firstMarked (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (hFH : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k) 𝔾)
    {M : CoveredSurface.{w + 1}} (f : X.1 ⟶ coveredSingle.obj M)
    (hf : ∀ i, OperadicNerve.Fam.Hom.index f.1 i = some (0 : Fin 1))
    [Small.{w} M.marked.surface] {q : M.marked.surface} (hq : M.marked.marks = {q})
    {G G' : (markedReading 𝔾).obj X ⥤ (PrOp.Fam.single T).total} (hG : IsUnaryLeg 𝔾 T X G)
    (hG' : IsUnaryLeg 𝔾 T X G') (u : firstMarkedLegs hId G ≅ firstMarkedLegs hId G') :
    ∃! θ : G ≅ G', ∀ D a y,
      θ.hom.app ((((markedReading 𝔾).map (comapObj (𝟭 _) (fun _ _ => trivial) D) X).obj ⟨a⟩).obj y)
        = (u.hom.app D a).app y := by
  obtain ⟨N, c, e, -, hc, hN, p, hp⟩ := exists_imageFusion f hf hq
  have hfac : ∀ {H : (markedReading 𝔾).obj X ⥤ (PrOp.Fam.single T).total},
      IsUnaryLeg 𝔾 T X H → ∃ Φ, IsUnaryLeg 𝔾 T ⟨coveredSingle.obj N, trivial⟩ Φ ∧
        Nonempty (fusionFunctor c ⋙ Φ ≅ H) := fun ⟨g, hg, hgH⟩ => by
    obtain ⟨g₀, hg₀, ⟨i⟩⟩ := (isUniversalHom_readHom hFH.2.2.1 (X := X)
      (Y := ⟨coveredSingle.obj N, trivial⟩) c hc).exists_comp_iso g
      (fun _ => some (0 : Fin 1)) ((funext hg).trans (index_readHom_bind h (X := X)
        (Y := ⟨coveredSingle.obj N, trivial⟩) c fun j hj => by
          obtain ⟨j', hj'⟩ := hc.exists_index j
          exact Option.some_ne_none j' (hj'.symm.trans hj)).symm)
    exact ⟨_, ⟨g₀, fun i => congrFun hg₀ i, rfl⟩, ⟨i ≪≫ eqToIso hgH⟩⟩
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := hfac hG
  obtain ⟨Φ', hΦ', ⟨i'⟩⟩ := hfac hG'
  obtain ⟨θ₀, hθ₀, huniq⟩ := existsUnique_iso_of_fusion h hFH.2.2.1 hc
    (isUniversal_markedTautCocone_of_isFactorizationHomology h hFH hN) hp hΦ hΦ'
    (firstMarkedLegsIso i ≪≫ u ≪≫ (firstMarkedLegsIso i').symm)
  refine ⟨i.symm ≪≫ θ₀ ≪≫ i', fun D a y => ?_, fun θ hθ => ?_⟩
  · exact (congrArg (fun t => i.inv.app _ ≫ t ≫ i'.hom.app _) (hθ₀ D a y)).trans
      (cancel (i.app _) (i'.app _) _)
  · rw [← huniq (i ≪≫ θ ≪≫ i'.symm) fun D a y =>
      congrArg (fun t => i.hom.app _ ≫ t ≫ i'.inv.app _) (hθ D a y)]
    ext1
    simp
where
  /-- A conjugate and back. -/
  cancel {B : Type (w + 1)} [Category.{w} B] {a a' b b' : B} (v : a ≅ b) (v' : a' ≅ b')
      (t : b ⟶ b') : v.inv ≫ (v.hom ≫ t ≫ v'.inv) ≫ v'.hom = t := by
    simp

end FactorizationHomology.Bridge

end
