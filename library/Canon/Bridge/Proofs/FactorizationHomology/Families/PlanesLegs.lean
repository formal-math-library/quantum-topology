/-
Coherent data on families of planes read through covers of families of planes by planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.PlanesAgreement
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.LegCells

/-!
# Agreement from legs at the planes

Let data on families of planes be read in further data through morphisms with universal
coordinates, one over every family of planes, each the value of a morphism of planes to it.
Then the further data agree with the given ones on families of planes.

* `FamPseudo.PlanesLegs`: such morphisms; `PlanesLegs.agreement`: the agreement they give.
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  (W : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P)
  {A : Pr.{w, w, w+1} k}

set_option linter.checkUnivs false in
/-- Morphisms with universal coordinates over the families of planes through which the values are
those of given data on planes. -/
structure PlanesLegs (Vp : PlanesPseudo A)
    (hA : W.HasValue (Surface.plane.{w + 1} false) A) where
  /-- The number of planes over a family. -/
  count : ℕ → ℕ
  /-- The planes over a family. -/
  union : ∀ n, Disk2Op.planes.{w + 1} (count n) ⟶ Disk2Op.planes.{w + 1} n
  /-- The morphism of the planes over a morphism. -/
  lift : ∀ {m n}, C(Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n,
    Disk2Op.planes.{w + 1} (count m) ⟶ Disk2Op.planes.{w + 1} (count n))
  lift_union : ∀ {m n} (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n),
    lift f ≫ union n = union m ≫ f
  lift_comp : ∀ {l m n} (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n), lift f ≫ lift g = lift (f ≫ g)
  /-- The leg. -/
  leg : ∀ n, planesPower A (count n) ⟶ planesPower A n
  isUniversal_leg : ∀ n, IsUniversalHom (leg n)
  /-- The leg is the value at the planes over the family. -/
  theta : ∀ n, (Vp.val (count n) n).obj ⟨union n⟩ ⟶ leg n
  /-- The value at a morphism, through the legs. -/
  cell : ∀ {m n} (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n),
    leg m ≫ (Frame.val (Frame.planesFrame hA m) (Frame.planesFrame hA n)).obj ⟨f⟩ ⟶
      (Vp.val (count m) (count n)).obj ⟨lift f⟩ ≫ leg n
  cell_natural : ∀ {m n} {f f' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    (c : Path.Homotopic.Quotient f f') (x : (planesPower A (count m)).total),
    cellApp ((Frame.val (Frame.planesFrame hA m) (Frame.planesFrame hA n)).map (X := ⟨f⟩)
        (Y := ⟨f'⟩) c) ((PrOp.Fam.Hom.functor (leg m)).obj x) ≫ cellApp (cell f') x =
      cellApp (cell f) x ≫ (PrOp.Fam.Hom.functor (leg n)).map (cellApp
        ((Vp.val (count m) (count n)).map (X := ⟨lift f⟩) (Y := ⟨lift f'⟩) (c.map lift)) x)
  cell_comp : ∀ {l m n} (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (x : (planesPower A (count l)).total),
    cellApp (Frame.comp (F := Frame.planesFrame hA l) (G := Frame.planesFrame hA m)
        (H := Frame.planesFrame hA n) f g) ((PrOp.Fam.Hom.functor (leg l)).obj x) ≫
      (PrOp.Fam.Hom.functor ((Frame.val (Frame.planesFrame hA m)
          (Frame.planesFrame hA n)).obj ⟨g⟩)).map (cellApp (cell f) x) ≫
        cellApp (cell g)
          ((PrOp.Fam.Hom.functor ((Vp.val (count l) (count m)).obj ⟨lift f⟩)).obj x) =
      cellApp (cell (f ≫ g)) x ≫ (PrOp.Fam.Hom.functor (leg n)).map
        (cellApp (Vp.comp (lift f) (lift g) (lift (f ≫ g)) (lift_comp f g)) x)

namespace PlanesLegs

variable {W} {Vp : PlanesPseudo A} {hA : W.HasValue (Surface.plane.{w + 1} false) A}
  (K : W.PlanesLegs Vp hA) {l m n : ℕ}

/-- The data on planes through the legs. -/
def pushCell (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) :
    (Vp.val (K.count m) (K.count n)).obj ⟨K.lift f⟩ ≫ K.leg n ⟶
      K.leg m ≫ (Vp.val m n).obj ⟨f⟩ :=
  hcomp (𝟙 _) (Groupoid.inv (K.theta n)) ≫
    Groupoid.inv (Vp.comp (K.lift f) (K.union n) (K.union m ≫ f) (K.lift_union f)) ≫
      Vp.comp (K.union m) f (K.union m ≫ f) rfl ≫ hcomp (K.theta m) (𝟙 _)

theorem pushCell_spec (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    {h : Disk2Op.planes.{w + 1} (K.count m) ⟶ Disk2Op.planes.{w + 1} n}
    (e : K.lift f ≫ K.union n = h) (e' : K.union m ≫ f = h)
    (x : (planesPower A (K.count m)).total) :
    cellApp (Vp.comp (K.lift f) (K.union n) h e) x ≫
        cellApp (K.theta n)
          ((PrOp.Fam.Hom.functor ((Vp.val (K.count m) (K.count n)).obj ⟨K.lift f⟩)).obj x) ≫
          cellApp (K.pushCell f) x =
      cellApp (Vp.comp (K.union m) f h e') x ≫
        (PrOp.Fam.Hom.functor ((Vp.val m n).obj ⟨f⟩)).map (cellApp (K.theta m) x) := by
  subst e'
  have hθ : hcomp (𝟙 ((Vp.val (K.count m) (K.count n)).obj ⟨K.lift f⟩)) (K.theta n) ≫
      hcomp (𝟙 _) (Groupoid.inv (K.theta n)) = 𝟙 _ := by
    rw [← hcomp_comp, Category.comp_id, Groupoid.comp_inv, hcomp_id]
  have h₁ : Vp.comp (K.lift f) (K.union n) (K.union m ≫ f) e ≫ hcomp (𝟙 _) (K.theta n) ≫
      K.pushCell f = Vp.comp (K.union m) f (K.union m ≫ f) rfl ≫ hcomp (K.theta m) (𝟙 _) := by
    rw [pushCell, reassoc_of% hθ, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]
  have h₂ := congrArg (fun t => cellApp t x) h₁
  simp only [cellApp_comp, cellApp_hcomp'] at h₂
  refine Eq.trans ?_ (h₂.trans (congrArg (_ ≫ ·) (Category.comp_id _)))
  refine congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)
  exact ((congrArg (· ≫ _) ((PrOp.Fam.Hom.functor (_ : planesPower A (K.count n) ⟶
    planesPower A n)).map_id _)).trans (Category.id_comp _)).symm

theorem isIso_comp_theta (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    {h : Disk2Op.planes.{w + 1} (K.count m) ⟶ Disk2Op.planes.{w + 1} n}
    (e : K.lift f ≫ K.union n = h) (x : (planesPower A (K.count m)).total) :
    IsIso (cellApp (Vp.comp (K.lift f) (K.union n) h e) x ≫ cellApp (K.theta n)
      ((PrOp.Fam.Hom.functor ((Vp.val (K.count m) (K.count n)).obj ⟨K.lift f⟩)).obj x)) := by
  have : IsIso (cellApp (Vp.comp (K.lift f) (K.union n) h e) x) :=
    inferInstanceAs (IsIso (((Vp.comp (K.lift f) (K.union n) h e).1.app x).hom))
  have : IsIso (cellApp (K.theta n)
      ((PrOp.Fam.Hom.functor ((Vp.val (K.count m) (K.count n)).obj ⟨K.lift f⟩)).obj x)) :=
    inferInstanceAs (IsIso (((K.theta n).1.app _).hom))
  exact IsIso.comp_isIso' ‹_› ‹_›

omit K in
theorem index_val_eq (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) :
    PrOp.Fam.Hom.index ((Frame.val (Frame.planesFrame hA m) (Frame.planesFrame hA n)).obj ⟨f⟩) =
      PrOp.Fam.Hom.index ((Vp.val m n).obj ⟨f⟩) :=
  (Frame.index_val (F := Frame.planesFrame hA m) (G := Frame.planesFrame hA n) f).trans
    (Vp.index_val f).symm

theorem exists_agreeCell (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) :
    ∃ b : (Frame.val (Frame.planesFrame hA m) (Frame.planesFrame hA n)).obj ⟨f⟩ ⟶
        (Vp.val m n).obj ⟨f⟩,
      ∀ x, cellApp b ((PrOp.Fam.Hom.functor (K.leg m)).obj x) =
        cellApp (K.cell f) x ≫ cellApp (K.pushCell f) x :=
  (K.isUniversal_leg m).exists_cell (index_val_eq (hA := hA) f) (K.cell f ≫ K.pushCell f)

/-- The identification at a morphism. -/
def agreeCell (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) :
    (Frame.val (Frame.planesFrame hA m) (Frame.planesFrame hA n)).obj ⟨f⟩ ⟶
      (Vp.val m n).obj ⟨f⟩ :=
  (K.exists_agreeCell f).choose

theorem agreeCell_spec (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (x : (planesPower A (K.count m)).total) :
    cellApp (K.agreeCell f) ((PrOp.Fam.Hom.functor (K.leg m)).obj x) =
      cellApp (K.cell f) x ≫ cellApp (K.pushCell f) x :=
  (K.exists_agreeCell f).choose_spec x

/-- The comparison on planes is natural in paths. -/
theorem pushCell_natural {f f' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    (γ : Path f f') (x : (planesPower A (K.count m)).total) :
    (PrOp.Fam.Hom.functor (K.leg n)).map (cellApp ((Vp.val (K.count m) (K.count n)).map
        (X := ⟨K.lift f⟩) (Y := ⟨K.lift f'⟩)
        (Path.Homotopic.Quotient.mk (γ.map K.lift.continuous))) x) ≫ cellApp (K.pushCell f') x =
      cellApp (K.pushCell f) x ≫ cellApp ((Vp.val m n).map (X := ⟨f⟩) (Y := ⟨f'⟩)
        (Path.Homotopic.Quotient.mk γ)) ((PrOp.Fam.Hom.functor (K.leg m)).obj x) := by
  have hp : pathPrecomp continuousComp_surfaceFam (K.union m) γ
        (rfl : K.union m ≫ f = _) (rfl : K.union m ≫ f' = _) =
      pathPostcomp continuousComp_surfaceFam (γ.map K.lift.continuous) (K.union n)
        (K.lift_union f) (K.lift_union f') :=
    Path.ext (funext fun t => (K.lift_union (γ t)).symm)
  have h₁ := Vp.comp_left (γ.map K.lift.continuous) (K.union n) (K.lift_union f) (K.lift_union f') x
  have h₂ := Vp.comp_right (K.union m) γ (rfl : K.union m ≫ f = _)
    (rfl : K.union m ≫ f' = _) x
  rw [hp] at h₂
  have := K.isIso_comp_theta f (K.lift_union f) x
  exact natural h₁ h₂ (K.pushCell_spec f (K.lift_union f) rfl x)
    (K.pushCell_spec f' (K.lift_union f') rfl x) (cellApp_naturality (K.theta n) _)
    (cellApp_naturality ((Vp.val m n).map (X := ⟨f⟩) (Y := ⟨f'⟩)
      (Path.Homotopic.Quotient.mk γ)) (cellApp (K.theta m) x))
where
  natural {D : Type _} [Category D] {o₀ o₁ o₂ o₃ o₄ o₅ o₈ o₉ o₁₀ o₁₁ : D}
      {P : o₀ ⟶ o₁} {C₀ : o₀ ⟶ o₂} {C₁ : o₁ ⟶ o₃} {uL : o₂ ⟶ o₃} {T : o₂ ⟶ o₄} {T' : o₃ ⟶ o₅}
      {lL : o₄ ⟶ o₅} {q : o₄ ⟶ o₈} {q' : o₅ ⟶ o₉} {D₀ : o₀ ⟶ o₁₀} {D₁ : o₁ ⟶ o₁₁}
      {vx : o₁₀ ⟶ o₁₁} {fT : o₁₀ ⟶ o₈} {fT' : o₁₁ ⟶ o₉} {vl : o₈ ⟶ o₉} [IsIso (C₀ ≫ T)]
      (h₁ : P ≫ C₁ = C₀ ≫ uL) (h₂ : P ≫ D₁ = D₀ ≫ vx) (s : C₀ ≫ T ≫ q = D₀ ≫ fT)
      (s' : C₁ ≫ T' ≫ q' = D₁ ≫ fT') (nT : uL ≫ T' = T ≫ lL) (nV : fT ≫ vl = vx ≫ fT') :
      lL ≫ q' = q ≫ vl := by
    rw [← cancel_epi (C₀ ≫ T), Category.assoc, ← reassoc_of% nT, ← reassoc_of% h₁, s',
      reassoc_of% h₂, ← nV, ← reassoc_of% s, Category.assoc]

/-- The comparison on planes is compatible with composition. -/
theorem pushCell_comp (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (x : (planesPower A (K.count l)).total) :
    (PrOp.Fam.Hom.functor (K.leg n)).map
        (cellApp (Vp.comp (K.lift f) (K.lift g) (K.lift (f ≫ g)) (K.lift_comp f g)) x) ≫
      cellApp (K.pushCell g)
          ((PrOp.Fam.Hom.functor ((Vp.val (K.count l) (K.count m)).obj ⟨K.lift f⟩)).obj x) ≫
        (PrOp.Fam.Hom.functor ((Vp.val m n).obj ⟨g⟩)).map (cellApp (K.pushCell f) x) =
      cellApp (K.pushCell (f ≫ g)) x ≫
        cellApp (Vp.comp f g (f ≫ g) rfl) ((PrOp.Fam.Hom.functor (K.leg l)).obj x) := by
  let L := (PrOp.Fam.Hom.functor ((Vp.val (K.count l) (K.count m)).obj ⟨K.lift f⟩)).obj x
  have eA : K.lift f ≫ (K.lift g ≫ K.union n) = K.lift (f ≫ g) ≫ K.union n := by
    rw [← Category.assoc, K.lift_comp]
  have eB : (K.union l ≫ f) ≫ g = K.lift (f ≫ g) ≫ K.union n := by
    rw [K.lift_union, Category.assoc]
  have h₁ := Vp.assoc (K.lift f) (K.lift g) (K.union n) _ (K.lift g ≫ K.union n)
    (K.lift (f ≫ g) ≫ K.union n) (K.lift_comp f g) rfl rfl eA x
  have h₂ := Vp.assoc (K.lift f) (K.union m) g (K.union l ≫ f) (K.lift g ≫ K.union n)
    (K.lift (f ≫ g) ≫ K.union n) (K.lift_union f) (K.lift_union g).symm eB eA x
  have h₃ := Vp.assoc (K.union l) f g (K.union l ≫ f) (f ≫ g) (K.lift (f ≫ g) ≫ K.union n) rfl
    rfl eB (K.lift_union (f ≫ g)).symm x
  have := K.isIso_comp_theta (f ≫ g) (rfl : K.lift (f ≫ g) ≫ K.union n = _) x
  exact compose h₁ h₂ h₃ (K.pushCell_spec g (rfl : K.lift g ≫ K.union n = _)
      (K.lift_union g).symm L)
    (map_three (PrOp.Fam.Hom.functor ((Vp.val m n).obj ⟨g⟩))
      (K.pushCell_spec f (K.lift_union f) rfl x))
    (K.pushCell_spec (f ≫ g) rfl (K.lift_union (f ≫ g)).symm x)
    (cellApp_naturality (K.theta n) _)
    (cellApp_naturality (Vp.comp f g (f ≫ g) rfl) (cellApp (K.theta l) x))
where
  map_three {D E : Type _} [Category D] [Category E] (G : D ⥤ E) {x₀ x₁ x₂ x₃ x₄ : D}
      {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₄} {d : x₀ ⟶ x₃} {e : x₃ ⟶ x₄}
      (h : a ≫ b ≫ c = d ≫ e) : G.map a ≫ G.map b ≫ G.map c = G.map d ≫ G.map e := by
    rw [← G.map_comp, ← G.map_comp, ← G.map_comp, h]
  compose {D : Type _} [Category D] {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ o₁₂ : D}
      {Cu : o₀ ⟶ o₁} {uLC : o₁ ⟶ o₂} {CA : o₀ ⟶ o₃} {Cg : o₃ ⟶ o₂} {CB : o₀ ⟶ o₄}
      {gCf : o₄ ⟶ o₅} {Dg : o₃ ⟶ o₅} {gT : o₅ ⟶ o₆} {gDf : o₄ ⟶ o₇} {D₂ : o₀ ⟶ o₈}
      {Cx : o₈ ⟶ o₇} {T : o₁ ⟶ o₉} {lLC : o₉ ⟶ o₁₀} {T₂ : o₂ ⟶ o₁₀} {qg : o₁₀ ⟶ o₆}
      {gqf : o₆ ⟶ o₁₁} {gfT : o₇ ⟶ o₁₁} {qfg : o₉ ⟶ o₁₂} {fgT : o₈ ⟶ o₁₂} {Cl : o₁₂ ⟶ o₁₁}
      [IsIso (Cu ≫ T)]
      (h₁ : Cu ≫ uLC = CA ≫ Cg) (h₂ : CB ≫ gCf = CA ≫ Dg) (h₃ : CB ≫ gDf = D₂ ≫ Cx)
      (sg : Cg ≫ T₂ ≫ qg = Dg ≫ gT) (sf : gCf ≫ gT ≫ gqf = gDf ≫ gfT)
      (sfg : Cu ≫ T ≫ qfg = D₂ ≫ fgT) (nT : uLC ≫ T₂ = T ≫ lLC)
      (nC : fgT ≫ Cl = Cx ≫ gfT) :
      lLC ≫ qg ≫ gqf = qfg ≫ Cl := by
    rw [← cancel_epi (Cu ≫ T), Category.assoc, ← reassoc_of% nT, reassoc_of% h₁, reassoc_of% sg,
      ← reassoc_of% h₂, sf, reassoc_of% h₃, ← nC, ← reassoc_of% sfg, Category.assoc]

/-- The agreement given by the legs. -/
def agreement : W.PlanesAgreement Vp hA where
  cell f := K.agreeCell f
  cell_natural {m n f f'} c := by
    induction c using Quotient.ind with | _ γ =>
    refine (K.isUniversal_leg m).cell_eq fun x => ?_
    have h₁ := K.cell_natural (Path.Homotopic.Quotient.mk γ) x
    refine (congrArg (_ ≫ ·) (K.agreeCell_spec f' x)).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (K.agreeCell_spec f x)).symm
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (K.pushCell_natural γ x)).trans
        (Category.assoc _ _ _).symm))
  cell_comp {l m n} f g := by
    refine (K.isUniversal_leg l).cell_eq fun x => ?_
    have e := cellApp_naturality (K.agreeCell g) (cellApp (K.pushCell f) x)
    refine (congrArg (_ ≫ ·) ((cellApp_hcomp' (K.agreeCell f) (K.agreeCell g) _).trans
      (congrArg (· ≫ _) ((congrArg _ (K.agreeCell_spec f x)).trans
        (Functor.map_comp _ _ _))))).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (K.agreeCell_spec (f ≫ g) x)).symm
    exact assemble (K.cell_comp f g x) e (K.agreeCell_spec g _) (K.pushCell_comp f g x)
where
  assemble {D : Type _} [Category D] {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ : D} {Gc : o₀ ⟶ o₁}
      {gc : o₁ ⟶ o₂} {gq : o₂ ⟶ o₃} {kv : o₃ ⟶ o₄} {kl : o₂ ⟶ o₅} {vq : o₅ ⟶ o₄}
      {cg : o₂ ⟶ o₆} {qg : o₆ ⟶ o₅} {cfg : o₀ ⟶ o₇} {lC : o₇ ⟶ o₆} {o₈ : D} {qfg : o₇ ⟶ o₈}
      {Cl : o₈ ⟶ o₄} (h : Gc ≫ gc ≫ cg = cfg ≫ lC) (e : gq ≫ kv = kl ≫ vq)
      (s : kl = cg ≫ qg) (p : lC ≫ qg ≫ vq = qfg ≫ Cl) :
      Gc ≫ (gc ≫ gq) ≫ kv = (cfg ≫ qfg) ≫ Cl := by
    rw [Category.assoc gc, e, s, Category.assoc cg, reassoc_of% h, p, Category.assoc]

end PlanesLegs

end FamPseudo

end FactorizationHomology.Bridge

end
