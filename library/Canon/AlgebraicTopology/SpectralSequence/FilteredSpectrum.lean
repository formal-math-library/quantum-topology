import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

noncomputable section

universe w v u

open CategoryTheory Limits Opposite

/-- A *filtered spectrum*: a tower `⋯ → X(1) → X(0) → X(-1) → ⋯`, a functor `ℤᵒᵖ ⥤ C`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.3.1.
Catalogue: ht-def-filtered-spectrum. -/
structure FilteredSpectrum (C : Type u) [Category.{v} C] where
  /-- The tower `n ↦ X(n)`, with `X(n) → X(m)` for `m ≤ n`. -/
  tower : ℤᵒᵖ ⥤ C

namespace FilteredSpectrum

variable {C : Type u} [Category.{v} C]

/-- A morphism `X → Y` of filtered spectra: a natural transformation `X.tower ⟶ Y.tower`, i.e. maps
`X(n) → Y(n)` commuting with the structure maps.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.3.1
(filtered spectra as functors `N(ℤ)ᵒᵖ → Sp`); Construction 2.3.3 (the spectral sequence of a
filtered spectrum).
Catalogue: ht-def-filtered-spectrum. -/
@[ext]
structure Hom (X Y : FilteredSpectrum C) where
  /-- The natural transformation `X(n) → Y(n)`. -/
  hom : X.tower ⟶ Y.tower

/-- The category of filtered spectra, with the morphisms `Hom` composed as natural
transformations; it is the functor category `ℤᵒᵖ ⥤ C`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.3.1;
Construction 2.3.3 (the spectral sequence of a filtered spectrum).
Catalogue: ht-def-filtered-spectrum. -/
instance category : Category.{v} (FilteredSpectrum C) where
  Hom := Hom
  id X := ⟨𝟙 X.tower⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

/-- The category of filtered spectra is Mathlib's functor category `ℤᵒᵖ ⥤ C`: `X ↦ X.tower`,
`f ↦ f.hom`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.3.1
(filtered spectra as functors `N(ℤ)ᵒᵖ → Sp`).
Catalogue: ht-def-filtered-spectrum. -/
def equivFunctor : FilteredSpectrum C ≌ (ℤᵒᵖ ⥤ C) where
  functor := { obj X := X.tower, map f := f.hom }
  inverse := { obj F := { tower := F }, map f := ⟨f⟩ }
  unitIso := NatIso.ofComponents
    (fun X => { hom := ⟨𝟙 X.tower⟩, inv := ⟨𝟙 X.tower⟩
                hom_inv_id := Hom.ext (Category.comp_id _)
                inv_hom_id := Hom.ext (Category.comp_id _) })
    (fun f => Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  counitIso := NatIso.ofComponents (fun F => Iso.refl F)
  functor_unitIso_comp _ := Category.id_comp _

variable (X : FilteredSpectrum C)

/-- The arrow `n → m` of `ℤᵒᵖ`, `m ≤ n`, indexing `X(n) → X(m)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.3.2.
Catalogue: ht-not-limit-and-fiber-notation-for-a-filtered-spectrum. -/
abbrev idx (n m : ℤ) (h : m ≤ n := by omega) : Arrow ℤᵒᵖ := Arrow.mk (homOfLE h).op

/-- The morphism `(n → m) ⟶ (n' → m')` of `Arrow ℤᵒᵖ`, `n' ≤ n`, `m' ≤ m`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.3.2.
Catalogue: ht-not-limit-and-fiber-notation-for-a-filtered-spectrum. -/
abbrev idxMap {n m n' m' : ℤ} (h : m ≤ n) (h' : m' ≤ n') (hn : n' ≤ n) (hm : m' ≤ m) :
    idx n m h ⟶ idx n' m' h' :=
  Arrow.homMk (homOfLE hn).op (homOfLE hm).op rfl

variable (S : SymmetricSpectrum.HomotopySetting.{w} C)

/-- `Arrow ℤᵒᵖ` is thin, so two morphisms of it with the same ends are equal.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.3.2.
Catalogue: ht-not-limit-and-fiber-notation-for-a-filtered-spectrum. -/
theorem idx_hom_ext {a b : Arrow ℤᵒᵖ} (f g : a ⟶ b) : f = g :=
  Arrow.hom_ext _ _ (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- `π_k(g)` commutes with the identification `π_k = π_{k'}` for `k = k'`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
theorem trueHomotopy_map_eqToHom {k k' : ℤ} (e : k = k') {A B : C} (g : A ⟶ B) :
    (S.trueHomotopy k).map g ≫ eqToHom (congrArg (fun k => (S.trueHomotopy k).obj B) e) =
      eqToHom (congrArg (fun k => (S.trueHomotopy k).obj A) e) ≫ (S.trueHomotopy k').map g := by
  subst e; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The fibres `(n → m) ↦ X(n, m) = F(X(n) → X(m))`, with `X(n, m) → X(n', m')`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.3.2.
Catalogue: ht-not-limit-and-fiber-notation-for-a-filtered-spectrum. -/
def fiberFunctor : Arrow ℤᵒᵖ ⥤ C := X.tower.mapArrow ⋙ S.fiber

/-- `X(n, m)`, the fibre of `X(n) → X(m)` for `m ≤ n`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 2.3.2.
Catalogue: ht-not-limit-and-fiber-notation-for-a-filtered-spectrum. -/
abbrev fiber (n m : ℤ) (h : m ≤ n := by omega) : C := (X.fiberFunctor S).obj (idx n m h)

/-- `π_k X(n, m) → π_k X(n', m')`, for `n' ≤ n`, `m' ≤ m`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
def homotopyFiberMap (k n m n' m' : ℤ) (h : m ≤ n := by omega) (h' : m' ≤ n' := by omega)
    (hn : n' ≤ n := by omega) (hm : m' ≤ m := by omega) :
    (S.trueHomotopy k).obj (X.fiber S n m) ⟶ (S.trueHomotopy k).obj (X.fiber S n' m') :=
  (S.trueHomotopy k).map ((X.fiberFunctor S).map (idxMap h h' hn hm))

/-- `Z_r^{s,t}(X)`, the image of `π_{t-s} X(s+r-1, s-1) → π_{t-s} X(s, s-1)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
def cycles (r s t : ℤ) (hr : 1 ≤ r := by omega) :
    AddSubgroup ((S.trueHomotopy (t - s)).obj (X.fiber S s (s - 1))) :=
  (X.homotopyFiberMap S (t - s) (s + r - 1) (s - 1) s (s - 1)).hom.range

/-- `B_r^{s,t}(X)`, the kernel of `Z_r^{s,t}(X) ↪ π_{t-s} X(s, s-1) → π_{t-s} X(s, s-r)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
def boundaries (r s t : ℤ) (hr : 1 ≤ r := by omega) : AddSubgroup (X.cycles S r s t) :=
  ((X.homotopyFiberMap S (t - s) s (s - 1) s (s - r)).hom.comp (X.cycles S r s t).subtype).ker

/-- The page `E_r^{s,t}(X) = Z_r^{s,t}(X)/B_r^{s,t}(X)`, `r ≥ 1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
abbrev page (r s t : ℤ) (hr : 1 ≤ r := by omega) : Type w :=
  X.cycles S r s t hr ⧸ X.boundaries S r s t hr

/-- The surjection `π_{t-s} X(s+r-1, s-1) ↠ Z_r^{s,t}(X) ↠ E_r^{s,t}(X)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
def toPage (r s t : ℤ) (hr : 1 ≤ r := by omega) :
    (S.trueHomotopy (t - s)).obj (X.fiber S (s + r - 1) (s - 1)) →+ X.page S r s t :=
  (QuotientAddGroup.mk' _).comp
    (X.homotopyFiberMap S (t - s) (s + r - 1) (s - 1) s (s - 1)).hom.rangeRestrict

/-- The boundary `δ : π_{t-s} X(s+r-1, s-1) → π_{t-s} X(s+r-1) → π_{t-s-1} X(s+r, s+r-1)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
def boundary (r s t : ℤ) (hr : 1 ≤ r := by omega) :
    (S.trueHomotopy (t - s)).obj (X.fiber S (s + r - 1) (s - 1)) ⟶
      (S.trueHomotopy (t + r - 1 - (s + r))).obj (X.fiber S (s + r) (s + r - 1)) :=
  (S.trueHomotopy (t - s)).map
      (S.fiberProj.app (X.tower.mapArrow.obj (idx (s + r - 1) (s - 1)))) ≫
    eqToHom (congrArg (fun k => (S.trueHomotopy k).obj (X.tower.obj (op (s + r - 1))))
      (show t - s = 1 + (t + r - 1 - (s + r)) by omega)) ≫
    S.fiberConnecting (t + r - 1 - (s + r))
      (X.tower.map (homOfLE (by omega : s + r - 1 ≤ s + r)).op)

/-- The lift `δ̃ : π_{t-s} X(s+r-1, s-1) → π_{t-s} X(s+r-1) → π_{t-s-1} X(s+2r-1, s+r-1)`
of `δ`, the connecting map of `X(s+2r-1) → X(s+r-1)`; its image in `π_{t-s-1} X(s+r, s+r-1)` is
`δ`, so `δ` lands in `Z_r^{s+r,t+r-1}(X)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
def boundaryLift (r s t : ℤ) (hr : 1 ≤ r := by omega) :
    (S.trueHomotopy (t - s)).obj (X.fiber S (s + r - 1) (s - 1)) ⟶
      (S.trueHomotopy (t + r - 1 - (s + r))).obj (X.fiber S (s + r + r - 1) (s + r - 1)) :=
  (S.trueHomotopy (t - s)).map
      (S.fiberProj.app (X.tower.mapArrow.obj (idx (s + r - 1) (s - 1)))) ≫
    eqToHom (congrArg (fun k => (S.trueHomotopy k).obj (X.tower.obj (op (s + r - 1))))
      (show t - s = 1 + (t + r - 1 - (s + r)) by omega)) ≫
    S.fiberConnecting (t + r - 1 - (s + r))
      (X.tower.map (homOfLE (by omega : s + r - 1 ≤ s + r + r - 1)).op)

/-- The differential `d_r : E_r^{s,t}(X) → E_r^{s+r,t+r-1}(X)`, `[y] ↦ [δ y]`: the factorisation
through `toPage` (`AddMonoidHom.liftOfSurjective`) of `y ↦ [δ̃ y]`, the class in
`E_r^{s+r,t+r-1}(X)` of the lift `δ̃ y ∈ π_{t-s-1} X(s+2r-1, s+r-1)` of `δ y ∈ Z_r^{s+r,t+r-1}(X)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
def differential (r s t : ℤ) (hr : 1 ≤ r := by omega) :
    X.page S r s t hr →+ X.page S r (s + r) (t + r - 1) hr :=
  (X.toPage S r s t hr).liftOfSurjective
    ((QuotientAddGroup.mk'_surjective _).comp (AddMonoidHom.rangeRestrict_surjective _))
    ⟨(X.toPage S r (s + r) (t + r - 1) hr).comp (X.boundaryLift S r s t hr).hom, by
      have trans : ∀ (k n m n' m' n'' m'' : ℤ) (h : m ≤ n) (h' : m' ≤ n') (h'' : m'' ≤ n'')
          (hn : n' ≤ n) (hm : m' ≤ m) (hn' : n'' ≤ n') (hm' : m'' ≤ m')
          (y : (S.trueHomotopy k).obj (X.fiber S n m h)),
          (X.homotopyFiberMap S k n' m' n'' m'' h' h'' hn' hm').hom
              ((X.homotopyFiberMap S k n m n' m' h h' hn hm).hom y) =
            (X.homotopyFiberMap S k n m n'' m'' h h'' (hn'.trans hn) (hm'.trans hm)).hom y := by
        intro k n m n' m' n'' m'' h h' h'' hn hm hn' hm' y
        rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, homotopyFiberMap,
          homotopyFiberMap, homotopyFiberMap, ← Functor.map_comp, ← Functor.map_comp,
          idx_hom_ext (_ ≫ _)]
      have zero_iff : ∀ (a b : ℤ)
          (y : (S.trueHomotopy (b - a)).obj (X.fiber S (a + r - 1) (a - 1))),
          X.toPage S r a b hr y = 0 ↔
            (X.homotopyFiberMap S (b - a) (a + r - 1) (a - 1) a (a - r)).hom y = 0 := by
        intro a b y
        rw [← trans (b - a) (a + r - 1) (a - 1) a (a - 1) a (a - r) (by omega) (by omega)
          (by omega) (by omega) le_rfl le_rfl (by omega)]
        exact QuotientAddGroup.eq_zero_iff _
      have naturality : ∀ {a b : Arrow C} (φ : a ⟶ b) (k : ℤ),
          S.fiberConnecting k a.hom ≫ (S.trueHomotopy k).map (S.fiber.map φ) =
            (S.trueHomotopy (1 + k)).map φ.right ≫ S.fiberConnecting k b.hom := by
        intro a b φ k
        have h₁ := S.fiberIncl.naturality φ
        have h₂ := (S.trueLoop k).naturality φ.right
        dsimp only [Functor.comp_map] at h₁ h₂
        simp only [SymmetricSpectrum.HomotopySetting.fiberConnecting, Category.assoc]
        rw [reassoc_of% h₂]
        congr 1
        erw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ h₁.symm
      intro y hy
      rw [AddMonoidHom.mem_ker] at hy ⊢
      rw [AddMonoidHom.comp_apply]
      rw [zero_iff] at hy ⊢
      have hy' :
          (X.homotopyFiberMap S (t - s) (s + r - 1) (s - 1) (s + r - r) (s - r)).hom y = 0 := by
        rw [← trans (t - s) (s + r - 1) (s - 1) s (s - r) (s + r - r) (s - r)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl, hy, map_zero]
      have hp₀ := (S.trueHomotopy (t - s)).congr_map (S.fiberProj.naturality
        (X.tower.mapArrow.map (idxMap (by omega : s - 1 ≤ s + r - 1) (by omega : s - r ≤ s + r - r)
          (by omega : s + r - r ≤ s + r - 1) (by omega : s - r ≤ s - 1))))
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hp₀
      have hp := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hp₀) y
      have hφ := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (naturality
        (X.tower.mapArrow.map (idxMap (by omega : s + r - 1 ≤ s + r + r - 1)
          (by omega : s + r - r ≤ s + r) (by omega : s + r ≤ s + r + r - 1)
          (by omega : s + r - r ≤ s + r - 1))) (t + r - 1 - (s + r))))
      have he := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (trueHomotopy_map_eqToHom S
        (show t - s = 1 + (t + r - 1 - (s + r)) by omega)
        (X.tower.map (homOfLE (by omega : s + r - r ≤ s + r - 1)).op)))
      refine (hφ _).trans ?_
      refine (congrArg (S.fiberConnecting (t + r - 1 - (s + r))
        (X.tower.map (homOfLE (by omega : s + r - r ≤ s + r)).op)).hom (he _).symm).trans ?_
      have h₀ := (congrArg ((S.trueHomotopy (t - s)).map
        (S.fiberProj.app (X.tower.mapArrow.obj (idx (s + r - r) (s - r) _)))).hom hy').trans
          (map_zero _)
      refine (congrArg (fun z => (S.fiberConnecting (t + r - 1 - (s + r))
        (X.tower.map (homOfLE (by omega : s + r - r ≤ s + r)).op)).hom
          ((eqToHom (congrArg (fun k => (S.trueHomotopy k).obj (X.tower.obj (op (s + r - r))))
            (show t - s = 1 + (t + r - 1 - (s + r)) by omega))).hom z))
              (hp.symm.trans h₀)).trans ?_
      exact (congrArg _ (map_zero _)).trans (map_zero _)⟩

/-- The natural map `X(n, m) → Y(n, m)` induced by a morphism `f : X → Y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
def fiberFunctorMap {X Y : FilteredSpectrum C} (f : X ⟶ Y) : X.fiberFunctor S ⟶ Y.fiberFunctor S :=
  Functor.whiskerRight ((Functor.mapArrowFunctor _ _).map f.hom) S.fiber

/-- `π_k X(n, m) → π_k Y(n, m)` induced by a morphism `f : X → Y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
def mapHomotopyFiber {X Y : FilteredSpectrum C} (f : X ⟶ Y) (k n m : ℤ) (h : m ≤ n := by omega) :
    (S.trueHomotopy k).obj (X.fiber S n m h) ⟶ (S.trueHomotopy k).obj (Y.fiber S n m h) :=
  (S.trueHomotopy k).map ((fiberFunctorMap S f).app (idx n m h))

/-- The map `Z_r^{s,t}(X) → Z_r^{s,t}(Y)` induced by a morphism `f : X → Y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3
(the spectral sequence of a filtered spectrum).
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
def mapCycles {X Y : FilteredSpectrum C} (f : X ⟶ Y) (r s t : ℤ) (hr : 1 ≤ r := by omega) :
    X.cycles S r s t hr →+ Y.cycles S r s t hr :=
  AddMonoidHom.codRestrict
    ((mapHomotopyFiber S f (t - s) s (s - 1) _).hom.comp (X.cycles S r s t hr).subtype) _ (by
      rintro ⟨_, y, rfl⟩
      have e := (S.trueHomotopy (t - s)).congr_map ((fiberFunctorMap S f).naturality
        (idxMap (by omega : s - 1 ≤ s + r - 1) (by omega : s - 1 ≤ s) (by omega) le_rfl))
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at e
      exact ⟨(mapHomotopyFiber S f (t - s) (s + r - 1) (s - 1)).hom y,
        (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) y).symm⟩)

/-- The map `B_r^{s,t}(X) → B_r^{s,t}(Y)` induced by a morphism `f : X → Y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3
(the spectral sequence of a filtered spectrum).
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
def mapBoundaries {X Y : FilteredSpectrum C} (f : X ⟶ Y) (r s t : ℤ) (hr : 1 ≤ r := by omega) :
    X.boundaries S r s t hr →+ Y.boundaries S r s t hr :=
  AddMonoidHom.codRestrict
    ((mapCycles S f r s t hr).comp (X.boundaries S r s t hr).subtype) _ (fun z => by
      have e := (S.trueHomotopy (t - s)).congr_map ((fiberFunctorMap S f).naturality
        (idxMap (by omega : s - 1 ≤ s) (by omega : s - r ≤ s) le_rfl (by omega)))
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at e
      exact AddMonoidHom.mem_ker.2
        ((DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) _).symm.trans
          ((congrArg (mapHomotopyFiber S f (t - s) s (s - r) _).hom
            (AddMonoidHom.mem_ker.1 z.2)).trans (map_zero _))))

/-- The map `E_r^{s,t}(X) → E_r^{s,t}(Y)` induced by a morphism `f : X → Y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3
(the spectral sequence of a filtered spectrum).
Catalogue: ht-con-spectral-sequence-of-a-filtered-object. -/
def mapPage {X Y : FilteredSpectrum C} (f : X ⟶ Y) (r s t : ℤ) (hr : 1 ≤ r := by omega) :
    X.page S r s t hr →+ Y.page S r s t hr :=
  QuotientAddGroup.map _ _ (mapCycles S f r s t hr) (fun _ hz => by
    have e := (S.trueHomotopy (t - s)).congr_map ((fiberFunctorMap S f).naturality
      (idxMap (by omega : s - 1 ≤ s) (by omega : s - r ≤ s) le_rfl (by omega)))
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at e
    exact AddMonoidHom.mem_ker.2
      ((DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e) _).symm.trans
        ((congrArg (mapHomotopyFiber S f (t - s) s (s - r) _).hom
          (AddMonoidHom.mem_ker.1 hz)).trans (map_zero _))))

/-- `E_∞^{s,t}(X)` for `X(i) ≃ 0` (`i < 0`): the intersection over `n ≥ s` of the images in
`π_{t-s} X(s)` of `π_{t-s}` of the composites `fib(X(n) → X(s-1)) → X(n) → X(s)`, the limit of
`⋯ ↪ E_{s+2}^{s,t}(X) ↪ E_{s+1}^{s,t}(X)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 2.3.3,
unnumbered remark (p. 48).
Catalogue: ht-not-e-infinity-page-of-a-spectral-sequence. -/
def eInfty (s t : ℤ) (_hX : ∀ i < 0, ∀ k, IsZero ((S.trueHomotopy k).obj (X.tower.obj (op i)))) :
    AddSubgroup ((S.trueHomotopy (t - s)).obj (X.tower.obj (op s))) :=
  ⨅ (n : ℤ) (hn : s ≤ n), ((S.trueHomotopy (t - s)).map
    (S.fiberProj.app (X.tower.mapArrow.obj (idx n (s - 1))) ≫
      X.tower.map (homOfLE hn).op)).hom.range

end FilteredSpectrum
