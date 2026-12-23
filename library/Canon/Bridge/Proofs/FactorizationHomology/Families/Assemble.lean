/-
Coherent data on all families from values at them.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.ValuesData
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pick

/-!
# Coherent data on all families

Values with cocones at all families, through which the multilinear cocones factor uniquely up to
unique isomorphism, give coherent data on all families, strict on identities.

* `FamPseudoOn.extensionData`: the morphisms and isomorphisms of cocones between values.
* `FamPseudoOn.assemble`: the coherent data of a choice of values.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : FamClass U hC}

/-- Morphisms on a path have one index map. -/
theorem FamClass.index_eq_of_path {X Y : Q.Wide} {f g : X ⟶ Y} (γ : Path f g) :
    OperadicNerve.Fam.Hom.index f.1 = OperadicNerve.Fam.Hom.index g.1 := by
  have h := ((OperadicNerve.Fam.isLocallyConstant_hom_index X.fam Y.fam).comp_continuous
    ((continuous_induced_dom : Continuous fun F : X ⟶ Y => F.1).comp γ.continuous)
    ).apply_eq_of_preconnectedSpace 0 1
  simpa using h

/-- An isomorphism of the functors of morphisms of families with one index map. -/
def cellOf {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y}
    (θ : PrOp.Fam.Hom.functor f ≅ PrOp.Fam.Hom.functor g)
    (h : PrOp.Fam.Hom.index f = PrOp.Fam.Hom.index g) : f ⟶ g :=
  ⟨θ, funext fun o => by
    cases o with
    | none => exact f.2.1.trans g.2.1.symm
    | some i => exact congrFun h i⟩

namespace FamPseudoOn

variable {P : C → Prop} {V : FamPseudoOn k Q P} {Large : C → Prop}
  (hL : ∀ {M N : C}, (M ⟶ N) → Large M → Large N)

/-- A family with values. -/
abbrev PickIndex (V : FamPseudoOn k Q P) (Large : C → Prop) :=
  Σ X : Q.Wide, Σ value : Fin X.fam.1 → Pr.{w, w, w+1} k, V.Pick Large X value

/-- The family of the values. -/
abbrev PickIndex.fam (i : PickIndex V Large) : PrOp.Fam.{w} k :=
  PrOp.Fam.of i.2.1

variable {i j : PickIndex V Large}

include hL in
/-- The index map of a morphism sends large members to zero categories. -/
theorem isAdmissible_index (f : i.1 ⟶ j.1) :
    IsAdmissible Large i.1 (Y := (PickIndex.fam j)) (OperadicNerve.Fam.Hom.index f.1) :=
  fun _ b h hl => j.2.2.isZeroCat b (hL (slot f.1 h) hl)

theorem hasMultiLegs_precomp (f : i.1 ⟶ j.1) :
    V.HasMultiLegs (Y := (PickIndex.fam j)) (OperadicNerve.Fam.Hom.index f.1) (j.2.2.col.precomp f) :=
  fun D d => by
    obtain ⟨h, hi, hf⟩ := j.2.2.hasMultiLegs D (d ≫ f)
    refine ⟨h, hi.trans (funext fun a => ?_), hf⟩
    exact (Option.bind_fun_some _).trans (OperadicNerve.Fam.Hom.index_comp d.1 f.1 a)

/-- A factorisation of the cocone of the target through that of the source. -/
abbrev Filler (i j : PickIndex V Large) (f : i.1 ⟶ j.1) :=
  V.Factor (X := i.1) (Y := PickIndex.fam i) (Z := PickIndex.fam j) i.2.2.col
    (OperadicNerve.Fam.Hom.index (X := i.1.fam) (Y := j.1.fam) f.1) (j.2.2.col.precomp f)

/-- The factorisation of an identity. -/
def idFiller (i : PickIndex V Large) : Filler i i (𝟙 i.1) where
  hom := 𝟙 _
  index_hom := rfl
  iso := i.2.2.col.postcompId ≪≫ i.2.2.col.precompId.symm

open Classical in
/-- The factorisation of a morphism: the identity for an identity. -/
def step (f : i.1 ⟶ j.1) : Filler i j f :=
  if h : ∃ e : i = j, f = eqToHom (congrArg Sigma.fst e) then cast (cast_eq h) (idFiller i)
  else i.2.2.out _ _ (isAdmissible_index hL f) _ (hasMultiLegs_precomp f)
where
  cast_eq {i j : PickIndex V Large} {f : i.1 ⟶ j.1}
      (h : ∃ e : i = j, f = eqToHom (congrArg Sigma.fst e)) :
      Filler i i (𝟙 i.1) = Filler i j f := by
    obtain ⟨rfl, rfl⟩ := h
    rfl

theorem step_id (i : PickIndex V Large) : step hL (𝟙 i.1) = idFiller i :=
  dif_pos ⟨rfl, rfl⟩

/-- The morphisms and isomorphisms of cocones between values. -/
def extensionData : DiskFunctor.ExtensionData V.diskFunctor
    (Sigma.fst : PickIndex V Large → Q.Wide) where
  obj i := Cat.of (PickIndex.fam i).total
  col i := i.2.2.col
  Good {i j} f Φ := ∃ h : (PickIndex.fam i) ⟶ (PickIndex.fam j),
    PrOp.Fam.Hom.index h = OperadicNerve.Fam.Hom.index f.1 ∧ PrOp.Fam.Hom.functor h = Φ
  good_id i := ⟨𝟙 _, rfl, rfl⟩
  good_comp := by
    rintro i j l f g _ _ ⟨h, hi, rfl⟩ ⟨h', hi', rfl⟩
    exact ⟨h ≫ h', funext fun a => (PrOp.Fam.Hom.index_comp h h' a).trans (by
      rw [hi, hi']; exact (OperadicNerve.Fam.Hom.index_comp f.1 g.1 a).symm), rfl⟩
  good_path := by
    rintro i j f g Φ γ ⟨h, hi, rfl⟩
    exact ⟨h, hi.trans (FamClass.index_eq_of_path γ), rfl⟩
  fn f := PrOp.Fam.Hom.functor (step hL f).hom
  good_fn f := ⟨(step hL f).hom, (step hL f).index_hom, rfl⟩
  filler f := (step hL f).iso
  existsUnique := by
    rintro i j f _ _ ⟨h, hi, rfl⟩ ⟨h', hi', rfl⟩ e
    exact i.2.2.existsUnique (PickIndex.fam j) _ (isAdmissible_index hL f) h h' hi hi' e

theorem fn_id (i : PickIndex V Large) : (extensionData hL).fn (𝟙 i.1) = 𝟭 (PickIndex.fam i).total :=
  congrArg (fun s : Filler i i (𝟙 i.1) => PrOp.Fam.Hom.functor s.hom) (step_id hL i)

theorem fillerApp_id (i : PickIndex V Large) (D : Q.In P) (d : D.1 ⟶ i.1)
    (x : (V.obj D).total)
    (e : ((extensionData hL).fn (𝟙 i.1)).obj ((i.2.2.col.cocone.leg D d).obj x) =
      (i.2.2.col.cocone.leg D (d ≫ 𝟙 i.1)).obj x) :
    ((extensionData hL).fillerApp (i := i) (j := i) (𝟙 i.1) D d x).hom = eqToHom e :=
  filler_app_congr (step_id hL i) e
where
  filler_app_congr {s : Filler i i (𝟙 i.1)} (hs : s = idFiller i)
      (e : (PrOp.Fam.Hom.functor s.hom).obj ((i.2.2.col.cocone.leg D d).obj x) =
        (i.2.2.col.cocone.leg D (d ≫ 𝟙 i.1)).obj x) :
      (s.iso.hom.hom.app D d).app x = eqToHom e := by
    subst hs
    refine (Category.id_comp _).trans ?_
    exact eqToHom_app (congrArg (i.2.2.col.cocone.leg D) (Category.comp_id d).symm) x

theorem mapId_eq (i : PickIndex V Large) :
    (extensionData hL).mapId i = eqToIso (fn_id hL i) := by
  refine ((extensionData hL).eq_mapId fun D d x => ?_).symm
  rw [fillerApp_id hL i D d x (by rw [fn_id, Category.comp_id]; rfl)]
  exact (eqToHom_app (fn_id hL i) ((i.2.2.col.cocone.leg D d).obj x)).trans
    (eqToHom_trans _ _).symm

theorem index_hom_eq_of_class {f g : i.1 ⟶ j.1} (c : Path.Homotopic.Quotient f g) :
    PrOp.Fam.Hom.index (step hL f).hom = PrOp.Fam.Hom.index (step hL g).hom := by
  induction c using Quotient.ind with | _ γ =>
  rw [(step hL f).index_hom, (step hL g).index_hom, FamClass.index_eq_of_path γ]

variable (value : C → Pr.{w, w, w+1} k)
  (pick : ∀ X : Q.Wide, V.Pick Large X fun l => value (X.fam.2 l))

/-- The chosen values at a family. -/
abbrev pickIndex (X : Q.Wide) : PickIndex V Large :=
  ⟨X, _, pick X⟩

/-- The morphism of families of the values of a morphism. -/
abbrev stepHom {X Y : Q.Wide} (f : X ⟶ Y) :
    (PickIndex.fam (pickIndex value pick X)) ⟶ (PickIndex.fam (pickIndex value pick Y)) :=
  (step hL (i := pickIndex value pick X) (j := pickIndex value pick Y) f).hom

theorem index_stepHom_comp {X Y Z : Q.Wide} (f : X ⟶ Y) (g : Y ⟶ Z) :
    PrOp.Fam.Hom.index (stepHom hL value pick (f ≫ g)) =
      PrOp.Fam.Hom.index (stepHom hL value pick f ≫ stepHom hL value pick g) :=
  (Factor.index_hom _).trans (funext fun a =>
    (OperadicNerve.Fam.Hom.index_comp f.1 g.1 a).trans (Eq.trans
      (congrArg₂ Option.bind
        (congrFun (step hL (i := pickIndex value pick X) (j := pickIndex value pick Y) f).index_hom
          a).symm
        (step hL (i := pickIndex value pick Y) (j := pickIndex value pick Z) g).index_hom.symm)
      (PrOp.Fam.Hom.index_comp (stepHom hL value pick f) (stepHom hL value pick g) a).symm))

/-- The coherent data on all families of a choice of values. -/
def assemble : FamPseudoOn k Q fun _ => True where
  value M _ := value M
  val X Y :=
    { obj f := stepHom hL value pick f.as
      map {f g} c := cellOf ((extensionData hL).classMap (i := pickIndex value pick X.1)
        (j := pickIndex value pick Y.1) c) (index_hom_eq_of_class hL c)
      map_id f := cell_ext fun x => congrArg (fun e => e.hom.app x)
        ((extensionData hL).pathMap_refl (i := pickIndex value pick X.1)
          (j := pickIndex value pick Y.1) f.as)
      map_comp c c' := cell_ext fun x => congrArg (fun e => e.hom.app x)
        ((extensionData hL).classMap_trans (i := pickIndex value pick X.1)
          (j := pickIndex value pick Y.1) c c') }
  index_val {X Y} f :=
    (step hL (i := pickIndex value pick X.1) (j := pickIndex value pick Y.1) f).index_hom
  val_id X := congrArg Factor.hom (step_id hL (pickIndex value pick X.1))
  comp {X Y Z} f g := cellOf ((extensionData hL).mapComp (i := pickIndex value pick X.1)
    (j := pickIndex value pick Y.1) (l := pickIndex value pick Z.1) f g (f ≫ g) rfl)
    (index_stepHom_comp hL value pick f g)
  comp_natural {X Y Z _ _ _ _} α β x := (extensionData hL).classMap_comp
    (i := pickIndex value pick X.1) (j := pickIndex value pick Y.1)
    (l := pickIndex value pick Z.1) α β x
  comp_assoc {X Y Z T} f g h x := by
    refine ((extensionData hL).mapComp_assoc (i₀ := pickIndex value pick X.1)
      (i₁ := pickIndex value pick Y.1) (i₂ := pickIndex value pick Z.1)
      (i₃ := pickIndex value pick T.1) f g h (f ≫ g) (g ≫ h) ((f ≫ g) ≫ h) rfl rfl rfl
      (Category.assoc f g h).symm x).trans ?_
    exact (congrArg (· ≫ _) ((extensionData hL).mapComp_congr (i := pickIndex value pick X.1)
      (j := pickIndex value pick Y.1) (l := pickIndex value pick T.1) f (g ≫ h)
      (Category.assoc f g h) _ rfl x)).trans (Category.assoc _ _ _)
  comp_id_left {X Y} g := cell_ext fun x => by
    refine Eq.trans ?_ (cellApp_eqToHom _ x).symm
    have e' : (extensionData hL).fn (i := pickIndex value pick X.1) (j := pickIndex value pick Y.1)
        (𝟙 X.1 ≫ g) = (extensionData hL).fn (i := pickIndex value pick X.1)
          (j := pickIndex value pick X.1) (𝟙 X.1) ⋙ (extensionData hL).fn
            (i := pickIndex value pick X.1) (j := pickIndex value pick Y.1) g :=
      (by rw [fn_id, Category.id_comp]; rfl)
    have e := (extensionData hL).mapComp_unit_left (i := pickIndex value pick X.1)
      (j := pickIndex value pick Y.1) g (fn_id hL _) (mapId_eq hL _) (𝟙 X.1 ≫ g) rfl e'
    exact (congrArg (fun t => t.hom.app x) e).trans (eqToHom_app e' x)
  comp_id_right {X Y} f := cell_ext fun x => by
    refine Eq.trans ?_ (cellApp_eqToHom _ x).symm
    have e' : (extensionData hL).fn (i := pickIndex value pick X.1) (j := pickIndex value pick Y.1)
        (f ≫ 𝟙 Y.1) = (extensionData hL).fn (i := pickIndex value pick X.1)
          (j := pickIndex value pick Y.1) f ⋙ (extensionData hL).fn
            (i := pickIndex value pick Y.1) (j := pickIndex value pick Y.1) (𝟙 Y.1) :=
      (by rw [fn_id, Category.comp_id]; rfl)
    have e := (extensionData hL).mapComp_unit_right (i := pickIndex value pick X.1)
      (j := pickIndex value pick Y.1) f (fn_id hL _) (mapId_eq hL _) (f ≫ 𝟙 Y.1) rfl e'
    exact (congrArg (fun t => t.hom.app x) e).trans (eqToHom_app e' x)

end FamPseudoOn

end FactorizationHomology.Bridge

end
