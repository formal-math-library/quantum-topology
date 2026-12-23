import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Truncation
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

universe u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace CategoryTheory.NFoldSimplicialObject

/-- The promotion is levelwise the set itself: its 1-simplices have the cardinality of `F(c)`.
Fails for the codiscrete promotion `[n] ↦ F(c)^{n+1}`.
Catalogue: qt-not-convention-presheaves-of-sets-implicitly-promoted-to-simplic. -/
theorem constSimplicialPresheaf_card {C : Type} [Category C] (F : C ⥤ Type) (c : C) :
    Nat.card ((((constSimplicialPresheaf C).obj F).obj c).obj (op ⦋1⦌)) = Nat.card (F.obj c) :=
  rfl

/-- Every face and degeneracy map of a promoted presheaf is the identity (constant simplicial
set). Fails for any non-constant promotion.
Catalogue: qt-not-convention-presheaves-of-sets-implicitly-promoted-to-simplic. -/
theorem constSimplicialPresheaf_map {C : Type} [Category C] (F : C ⥤ Type) (c : C)
    {p q : SimplexCategoryᵒᵖ} (f : p ⟶ q) :
    (((constSimplicialPresheaf C).obj F).obj c).map f = 𝟙 _ :=
  rfl

/-- A category with a terminal object need not be cofiltered:
`WithTerminal (Discrete Bool)` has a terminal object and no cone over its two objects `false`,
`true`. This guards against confusing filtered with cofiltered.
Catalogue: qt-def-cofiltered-category. -/
theorem not_isCofiltered_withTerminal :
    HasTerminal (WithTerminal (Discrete Bool)) ∧ ¬ IsCofiltered (WithTerminal (Discrete Bool)) := by
  refine ⟨inferInstance, fun _ => ?_⟩
  obtain ⟨W, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs (WithTerminal.of (⟨false⟩ : Discrete Bool))
    (WithTerminal.of ⟨true⟩)
  cases W with
  | of b =>
    exact absurd ((Discrete.eq_of_hom (X := b) (Y := ⟨false⟩) f).symm.trans
      (Discrete.eq_of_hom (X := b) (Y := ⟨true⟩) g)) Bool.false_ne_true
  | star => exact PEmpty.elim f

/-- A category with an initial object is cofiltered.
Catalogue: qt-def-cofiltered-category. -/
theorem isCofiltered_of_initial (D : Type) [Category D] [HasInitial D] : IsCofiltered D :=
  IsCofiltered.of_hasInitial D

/-- `τ_1` of a 2-fold object sets the discarded coordinate to `[0]`, not `[1]`.
Catalogue: qt-con-k-truncation. -/
theorem truncation_obj_last (a : Fin 1 → SimplexCategoryᵒᵖ) :
    ((truncation 1 1).obj (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 1)).obj a = op ⦋0⦌ :=
  rfl

/-- `τ_1` keeps the first coordinate: fails if all coordinates are set to `[0]` or the kept
block is the last one.
Catalogue: qt-con-k-truncation. -/
theorem truncation_obj_first (a : Fin 1 → SimplexCategoryᵒᵖ) :
    ((truncation 1 1).obj (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0)).obj a = a 0 :=
  rfl

/-- Degenerate case `m = 0`: `τ_n` on n-fold objects is the identity on objects (an
off-by-one kept block would fail).
Catalogue: qt-con-k-truncation. -/
theorem truncation_self {C : Type} [Category C] {n : ℕ} (X : NFoldSimplicialObject (n + 0) C)
    (a : Fin n → SimplexCategoryᵒᵖ) : ((truncation n 0).obj X).obj a = X.obj a := by
  change X.obj ((appendZero n 0).obj a) = X.obj a
  congr 1
  funext j
  exact congrArg (fun F : (Fin n → SimplexCategoryᵒᵖ) ⥤ SimplexCategoryᵒᵖ => F.obj a)
    (dif_pos j.isLt)

/-- `ε` reads the old coordinates from the first `n`; fails if the new coordinate is put first.
Catalogue: qt-con-extension-functor-for-n-fold-segal-spaces. -/
theorem extension_obj (a : Fin 2 → SimplexCategoryᵒᵖ) :
    ((extension 1).obj (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0)).obj a = a 0 :=
  rfl

/-- `ε` ignores the last component of a morphism: identity structure maps in the last index.
Catalogue: qt-con-extension-functor-for-n-fold-segal-spaces. -/
theorem extension_map {a b : Fin 2 → SimplexCategoryᵒᵖ} (φ : a ⟶ b) :
    ((extension 1).obj (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0)).map φ = φ 0 :=
  rfl

/-- The unit `id → τ_n ∘ ε` of `ε ⊣ τ_n` is the identity (Calaque–Scheimbauer §2.4.2): the
extension only adds identities. Fails if `ε` puts the new coordinate first.
Catalogue: qt-con-extension-functor-for-n-fold-segal-spaces. -/
theorem truncation_extension_obj {C : Type} [Category C] {n : ℕ}
    (X : NFoldSimplicialObject n C) (a : Fin n → SimplexCategoryᵒᵖ) :
    ((truncation n 1).obj ((extension n).obj X)).obj a = X.obj a := by
  change X.obj (fun j => ((appendZero n 1).obj a) j.castSucc) = X.obj a
  congr 1
  funext j
  exact congrArg (fun F : (Fin n → SimplexCategoryᵒᵖ) ⥤ SimplexCategoryᵒᵖ => F.obj a)
    (dif_pos j.isLt)

/-- `(ηX)_k` is the thin realization of the simplicial space `X_{k,•}` in the LAST coordinate.
Fails if the first coordinate is realized, the fat realization is used or the last
coordinate is evaluated at `[0]` instead of realized.
Catalogue: qt-con-inverting-functor-formal-inversion-of-top-morphisms-for-n-fo. -/
theorem inversion_obj (n : ℕ) (X : NFoldSimplicialObject (n + 1) DeltaGenerated.{u})
    (a : Fin n → SimplexCategoryᵒᵖ) :
    ((inversion n).obj X).obj a = TopCat.toDeltaGenerated.obj
      (SimplicialObject.geometricRealization.obj
        ((curryAt (Fin.last n) X ⋙ (evaluation _ _).obj a) ⋙
          DeltaGenerated.deltaGeneratedToTop)) :=
  rfl

/-- Every point of a coend in `TopCat` lies in the image of some `coend.ι F j`. -/
theorem coend_topCat_surj {J : Type} [SmallCategory J] (F : Jᵒᵖ ⥤ J ⥤ TopCat.{u})
    [HasCoend F] (x : (coend F : TopCat.{u})) : ∃ j y, (coend.ι F j).hom y = x := by
  have h := isColimitOfPreserves (forget TopCat.{u})
    (colimit.isColimit (MultispanIndex.multispan (multispanIndexCoend F)))
  obtain ⟨k, y, hy⟩ := Types.jointly_surjective _ h x
  cases k with
  | left a =>
    refine ⟨_, ((multispanIndexCoend F).fst a).hom y, ?_⟩
    rw [← hy]
    exact congrArg (fun f => f y)
      (congrArg (forget TopCat).map
        (colimit.w (MultispanIndex.multispan (multispanIndexCoend F))
          (WalkingMultispan.Hom.fst a)))
  | right j => exact ⟨j, y, hy⟩

/-- The thin realization of a simplicial space with at most one point in each level has at most
one point: every `|z, t|` with `z ∈ Z_j` is identified with `|z₀, ∗|` along `[j] → [0]`. -/
theorem realization_subsingleton (Z : SimplicialObject TopCat.{u})
    (hZ : ∀ k, Subsingleton (Z.obj k)) :
    Subsingleton (SimplicialObject.geometricRealization.obj Z) := by
  have key : ∀ x : SimplicialObject.geometricRealization.obj Z, ∃ z : Z.obj (op ⦋0⦌),
      x = (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 _)).obj Z) ⦋0⦌).hom
        (z, (default : toTop.{u}.obj ⦋0⦌)) := by
    intro x
    obtain ⟨j, ⟨z, t⟩, rfl⟩ := coend_topCat_surj _ x
    let g : j ⟶ ⦋0⦌ := SimplexCategory.const j ⦋0⦌ 0
    refine ⟨(Z.map (SimplexCategory.const ⦋0⦌ j 0).op).hom z, ?_⟩
    have c := congrArg (fun f => f.hom
      ((Z.map (SimplexCategory.const ⦋0⦌ j 0).op).hom z, t))
      (coend.condition ((SimplexCategory.realizationBifunctor (𝟭 _)).obj Z) g)
    refine (Eq.trans ?_ c).trans ?_
    · exact congrArg _ (Prod.ext ((hZ _).elim _ _) rfl)
    · exact congrArg (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 _)).obj Z) ⦋0⦌).hom
        (Prod.ext rfl (@Subsingleton.elim (toTop.{u}.obj ⦋0⦌) _ _ _))
  refine ⟨fun x y => ?_⟩
  obtain ⟨z, rfl⟩ := key x
  obtain ⟨z', rfl⟩ := key y
  rw [(hZ _).elim z z']

/-- The thin realization of a simplicial space with no vertices is empty. -/
theorem realization_isEmpty (Z : SimplicialObject TopCat.{u}) (hZ : IsEmpty (Z.obj (op ⦋0⦌))) :
    IsEmpty (SimplicialObject.geometricRealization.obj Z) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨j, ⟨z, t⟩, -⟩ := coend_topCat_surj _ x
  exact hZ.false ((Z.map (SimplexCategory.const ⦋0⦌ j 0).op).hom z)

/-- `η(εY)` is a point (at most one point) at every level where `Y` is: the thin realization of
a constant simplicial space on a point is a point. Fails for the fat realization, whose value
on the constant point is infinite-dimensional.
Catalogue: qt-con-inverting-functor-formal-inversion-of-top-morphisms-for-n-fo. -/
theorem inversion_extension_subsingleton (n : ℕ) (Y : NFoldSimplicialObject n DeltaGenerated.{u})
    (a : Fin n → SimplexCategoryᵒᵖ) [Subsingleton (Y.obj a)] :
    Subsingleton (((inversion n).obj ((extension n).obj Y)).obj a) := by
  refine realization_subsingleton _ fun k => ?_
  have e : (fun j : Fin n => (insertCoordinate (Fin.last n)).obj (k, a) j.castSucc) = a :=
    funext fun j => by
      simp only [insertCoordinate, Fin.insertNth_last', Functor.pi'_obj, Fin.snoc_castSucc,
        Functor.comp_obj, Prod.snd_obj, Pi.eval_obj]
  have := ‹Subsingleton (Y.obj a)›
  rw [← e] at this
  exact this

/-- `(ηX)_a` is empty when `X_{a,[0]}` is empty: the realization has no points without vertices.
Fails for a constant-point `η`.
Catalogue: qt-con-inverting-functor-formal-inversion-of-top-morphisms-for-n-fo. -/
theorem inversion_isEmpty (n : ℕ) (X : NFoldSimplicialObject (n + 1) DeltaGenerated.{u})
    (a : Fin n → SimplexCategoryᵒᵖ) (h : IsEmpty (((curryAt (Fin.last n) X).obj (op ⦋0⦌)).obj a)) :
    IsEmpty (((inversion n).obj X).obj a) :=
  realization_isEmpty _ h

/-- `cosk₀` of the constant `Bool` at level `[1]` is `Bool²`, four points (catches a
missing vertex, `Y^k` for `Y^{k+1}`).
Catalogue: qt-con-coskeleton. -/
theorem coskZero_card_one :
    Nat.card (((coskZero (C := Type) (m := 0)).obj ((Functor.const _).obj Bool)).obj
      fun _ => op ⦋1⦌) = 4 := by
  change Nat.card (∏ᶜ fun _ : Fin 2 => Bool) = 4
  rw [Nat.card_congr (Types.productIso _).toEquiv]
  simp [Nat.card_eq_fintype_card]

/-- Degenerate case: `cosk₀ Y` at level `[0]` is `Y` itself, two points for `Bool` (catches
an off-by-one in the number of factors).
Catalogue: qt-con-coskeleton. -/
theorem coskZero_card_zero :
    Nat.card (((coskZero (C := Type) (m := 0)).obj ((Functor.const _).obj Bool)).obj
      fun _ => op ⦋0⦌) = 2 := by
  change Nat.card (∏ᶜ fun _ : Fin 1 => Bool) = 2
  rw [Nat.card_congr (Types.productIso _).toEquiv]
  simp [Nat.card_eq_fintype_card]

/-- Truncating once sets the FIRST coordinate to `[0]` (catches zeroing the last one).
Catalogue: qt-con-coskeleton. -/
theorem bottomTruncation_obj_zero (b : Fin 1 → SimplexCategoryᵒᵖ) :
    (bottomTruncation 1 (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 :
      NFoldSimplicialObject (1 + 1) SimplexCategoryᵒᵖ)).obj b = op ⦋0⦌ :=
  rfl

/-- Truncating once keeps the later coordinates, in order.
Catalogue: qt-con-coskeleton. -/
theorem bottomTruncation_obj_free (b : Fin 1 → SimplexCategoryᵒᵖ) :
    (bottomTruncation 1 (Pi.eval (fun _ => SimplexCategoryᵒᵖ) 1 :
      NFoldSimplicialObject (1 + 1) SimplexCategoryᵒᵖ)).obj b = b 0 :=
  rfl

/-- `preL^l_x(X)_a` is the homotopy pullback of the coskeleton unit `X_a → cosk^l_0(X)_a` along
the point `x_a`. Fails if the identity replaces the unit or the cospan legs are swapped.
Catalogue: qt-def-the-l-hybrid-localization-l-l-x-x-at-an-object-x. -/
theorem preLocalization_obj (l m : ℕ) (X : NFoldSimplicialObject (m + l) DeltaGenerated.{u})
    (x : X.obj fun _ => op ⦋0⦌) (a : Fin (m + l) → SimplexCategoryᵒᵖ) :
    (preLocalization l X x).obj a = TopCat.toDeltaGenerated.obj (TopCat.of
      (ContinuousMap.HomotopyPullback
        (DeltaGenerated.deltaGeneratedToTop.map ((coskUnit l X).app a)).hom
        (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x) ≫
          DeltaGenerated.deltaGeneratedToTop.map (X.map (fromZero a)) ≫
            DeltaGenerated.deltaGeneratedToTop.map ((coskUnit l X).app a)).hom)) :=
  rfl

/-- `L^l_x(X)_{0,k}` is a point for `l ≥ 1`: the point levels are in the first `l` coordinates.
Fails if the point levels are put in the last coordinates.
Catalogue: qt-def-the-l-hybrid-localization-l-l-x-x-at-an-object-x. -/
theorem HybridLocalization.unique_of_first_zero {l m : ℕ} {hl : 1 ≤ l + 1}
    {X : NFoldSimplicialObject (m + (l + 1)) DeltaGenerated.{u}} {x : X.obj fun _ => op ⦋0⦌}
    (L : HybridLocalization (l + 1) hl X x) (a : Fin (m + (l + 1)) → SimplexCategoryᵒᵖ)
    (ha : (a ⟨0, by omega⟩).unop.len = 0) : Nonempty (Unique (L.obj.obj a)) :=
  L.unique a ⟨0, by omega⟩ (Nat.succ_pos l) ha

/-- The Segal space `N(Bℤ)`: the nerve of the group `ℤ` (one object), levelwise discrete. -/
noncomputable def nerveBZ : NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ nerve (SingleObj (Multiplicative ℤ)) ⋙
    TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- The object of `N(Bℤ)`: the unique point of `X_0`. -/
def nerveBZPt : nerveBZ.obj fun _ => op ⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))

/-- `N(Bℤ)` is not degenerate: `X_1 = ℤ` has distinct points `0` and `1`. -/
theorem nerveBZ_one_nontrivial : ¬ Subsingleton (nerveBZ.obj fun _ => op ⦋1⦌) := by
  intro h
  let s := SingleObj.star (Multiplicative ℤ)
  have h' : Subsingleton (ComposableArrows (SingleObj (Multiplicative ℤ)) 1) := h
  have e := congrArg (fun F : ComposableArrows (SingleObj (Multiplicative ℤ)) 1 => F.map' 0 1)
    (h'.elim (ComposableArrows.mk₁ (X₀ := s) (X₁ := s) (Multiplicative.ofAdd (0 : ℤ)))
      (ComposableArrows.mk₁ (X₀ := s) (X₁ := s) (Multiplicative.ofAdd 1)))
  exact absurd (congrArg Multiplicative.toAdd e) (by decide)

theorem composableArrows_int_subsingleton {n : ℕ} (hn : n = 0) :
    Subsingleton (ComposableArrows (SingleObj (Multiplicative ℤ)) n) := by
  subst hn
  refine ⟨fun F G => Functor.ext (fun _ => rfl) fun i j f => ?_⟩
  have hi : i = j := Fin.ext (by omega)
  subst hi
  have : f = 𝟙 i := Subsingleton.elim _ _
  subst this
  simp

/-- A finite product of delta-generated spaces with at most one point has at most one point. -/
theorem deltaGenerated_pi_subsingleton {ι : Type} (Z : ι → DeltaGenerated.{0})
    (hZ : ∀ i, Subsingleton (Z i)) [HasProduct Z] : Subsingleton (∏ᶜ Z : DeltaGenerated.{0}) := by
  refine ⟨fun p q => ?_⟩
  let P : DeltaGenerated.{0} := TopCat.toDeltaGenerated.obj (TopCat.of PUnit)
  let fp : P ⟶ ∏ᶜ Z := ⟨TopCat.ofHom (ContinuousMap.const _ p)⟩
  let fq : P ⟶ ∏ᶜ Z := ⟨TopCat.ofHom (ContinuousMap.const _ q)⟩
  have h : fp = fq := Pi.hom_ext _ _ fun i => by
    ext x
    exact (hZ i).elim _ _
  exact congrArg (fun f : P ⟶ ∏ᶜ Z => f.hom.hom PUnit.unit) h

/-- The homotopy pullback of a cospan of spaces with at most one point, whose legs are
inhabited, is a point. -/
theorem homotopyPullback_unique_of_subsingleton (F : WalkingCospan ⥤ TopCat.{0})
    (h : ∀ j, Subsingleton (F.obj j)) (j₀ : F.obj WalkingCospan.left)
    (j₁ : F.obj WalkingCospan.right) :
    Nonempty (Unique (TopCat.homotopyPullbackFunctor.obj F)) :=
  ⟨⟨⟨⟨(ContinuousMap.const _ ((F.map WalkingCospan.Hom.inl).hom j₀), j₀, j₁),
    rfl, (h _).elim _ _⟩⟩,
    fun _ => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => (h _).elim _ _)
      (Prod.ext ((h _).elim _ _) ((h _).elim _ _)))⟩⟩

/-- Inhabitant (A4): `L^1_x(N(Bℤ))` at the object `x`. `N(Bℤ)` is reduced (`X_0 = *`), so
`preL^1_x` is already a point at level `0` and is itself the hybrid localization. -/
noncomputable def hybridLocNerveBZ : HybridLocalization 1 le_rfl nerveBZ nerveBZPt where
  obj := preLocalization 1 nerveBZ nerveBZPt
  unique a i hi ha := by
    obtain rfl : i = 0 := Fin.ext (by omega)
    refine homotopyPullback_unique_of_subsingleton _ ?_ ?_ PUnit.unit
    · rintro (_ | _ | _)
      · exact deltaGenerated_pi_subsingleton _ fun _ => composableArrows_int_subsingleton rfl
      · exact composableArrows_int_subsingleton ha
      · exact inferInstanceAs (Subsingleton PUnit)
    · exact (Functor.const _).obj (SingleObj.star (Multiplicative ℤ))
  iso := Iso.refl _

/-- The smallest case `l = 1` is inhabited: `L^1_x(N(Bℤ))` exists.
Catalogue: qt-def-the-l-hybrid-localization-l-l-x-x-at-an-object-x. -/
theorem hybridLocalization_one_nonempty :
    Nonempty (HybridLocalization 1 le_rfl nerveBZ nerveBZPt) :=
  ⟨hybridLocNerveBZ⟩

/-- The 2-fold Segal space `ε(N(Bℤ))`, on `0 + 2` coordinates. -/
noncomputable abbrev extNerveBZ : NFoldSimplicialObject (0 + 2) DeltaGenerated.{0} :=
  (extension 1).obj nerveBZ

/-- The multi-index `([1],[0])`. -/
abbrev indexOneZero : Fin (0 + 2) → SimplexCategoryᵒᵖ := ![op ⦋1⦌, op ⦋0⦌]

/-- The arrow `n ∈ ℤ` of `N(Bℤ)_1`. -/
def nerveBZArrow (n : ℤ) : ComposableArrows (SingleObj (Multiplicative ℤ)) 1 :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (Multiplicative.ofAdd n)

/-- The unit `ε(N(Bℤ)) → cosk^2_0` at `([1],[0])`, in `TopCat`. -/
noncomputable abbrev extNerveBZUnit :=
  (DeltaGenerated.deltaGeneratedToTop.map ((coskUnit 2 extNerveBZ).app indexOneZero)).hom

/-- The point `nerveBZPt` pushed to `cosk^2_0` at `([1],[0])`, in `TopCat`. -/
noncomputable abbrev extNerveBZBase :=
  (TopCat.ofHom (ContinuousMap.const PUnit.{1} (nerveBZPt : extNerveBZ.obj fun _ => op ⦋0⦌)) ≫
    DeltaGenerated.deltaGeneratedToTop.map (extNerveBZ.map (fromZero indexOneZero)) ≫
      DeltaGenerated.deltaGeneratedToTop.map ((coskUnit 2 extNerveBZ).app indexOneZero)).hom

/-- `cosk^2_0(ε(N(Bℤ)))` at `([1],[0])` is a product of copies of `X_{0,0} = *`. -/
theorem extNerveBZ_cosk_eq : ∀ a b : (DeltaGenerated.deltaGeneratedToTop.obj
    (((coskeleton (m := 0) 2).obj (bottomTruncation 2 extNerveBZ)).obj indexOneZero) : Type),
    a = b :=
  (deltaGenerated_pi_subsingleton _ fun _ =>
    deltaGenerated_pi_subsingleton _ fun _ => composableArrows_int_subsingleton rfl).elim

/-- The point of `preL^2_x(ε(N(Bℤ)))_{[1],[0]}` over an arrow `y`, with constant path. -/
noncomputable def preLocExtNerveBZPt (y : ComposableArrows (SingleObj (Multiplicative ℤ)) 1) :
    ((preLocalization 2 extNerveBZ nerveBZPt).obj indexOneZero : Type) :=
  show ContinuousMap.HomotopyPullback extNerveBZUnit extNerveBZBase from
    ⟨(ContinuousMap.const _ (extNerveBZUnit y), y, PUnit.unit), rfl, extNerveBZ_cosk_eq _ _⟩

/-- The projection of `preL^2_x(ε(N(Bℤ)))_{[1],[0]}` to the arrow in `X_{[1],[0]} = ℤ`. -/
def preLocExtNerveBZProj (p : ((preLocalization 2 extNerveBZ nerveBZPt).obj indexOneZero : Type)) :
    TopCat.discrete.obj (ComposableArrows (SingleObj (Multiplicative ℤ)) 1) :=
  (show ContinuousMap.HomotopyPullback extNerveBZUnit extNerveBZBase from p).1.2.1

/-- The projection to the discrete space of arrows is continuous. -/
theorem preLocExtNerveBZProj_continuous : Continuous preLocExtNerveBZProj := by
  have h1 : Continuous fun p : ContinuousMap.HomotopyPullback extNerveBZUnit extNerveBZBase =>
      p.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  exact (Topology.WithGeneratedByTopology.continuous_equiv (X := fun n : ℕ => Fin n → ℝ)
    (Y := TopCat.discrete.obj (ComposableArrows (SingleObj (Multiplicative ℤ)) 1))).comp
      (h1.comp (Topology.WithGeneratedByTopology.continuous_equiv (X := fun n : ℕ => Fin n → ℝ)
        (Y := ContinuousMap.HomotopyPullback extNerveBZUnit extNerveBZBase)))

/-- For the 2-fold Segal space `ε(N(Bℤ))` at its object, `preL^2_x` at the level `([1],[0])` is
`ℤ`, discrete, with more than one path component, so it is not `≃ *`. Fails if the identity
replaces the coskeleton unit: the level is then a point.
Catalogue: qt-def-the-l-hybrid-localization-l-l-x-x-at-an-object-x. -/
theorem preLocalization_two_not_connected :
    ¬ Subsingleton
      (ZerothHomotopy ((preLocalization 2 extNerveBZ nerveBZPt).obj indexOneZero)) := by
  intro h
  obtain ⟨γ⟩ := Quotient.exact (h.elim (ZerothHomotopy.mk (preLocExtNerveBZPt (nerveBZArrow 0)))
    (ZerothHomotopy.mk (preLocExtNerveBZPt (nerveBZArrow 1))))
  have : DiscreteTopology
      (TopCat.discrete.obj (ComposableArrows (SingleObj (Multiplicative ℤ)) 1)) := ⟨rfl⟩
  have hc := PreconnectedSpace.constant inferInstance
    (preLocExtNerveBZProj_continuous.comp γ.continuous) (x := (0 : unitInterval)) (y := 1)
  simp only [Function.comp_apply, Path.source, Path.target] at hc
  have e : nerveBZArrow 0 = nerveBZArrow 1 := hc
  exact absurd (congrArg (fun F : ComposableArrows (SingleObj (Multiplicative ℤ)) 1 =>
    Multiplicative.toAdd (F.map' 0 1)) e) (by decide)

/-- `π₀` of delta-generated spaces, as a functor to types. -/
noncomputable def pi0DeltaGenerated : DeltaGenerated.{0} ⥤ Type where
  obj X := ZerothHomotopy X
  map f := TypeCat.ofHom (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f.hom.hom)
    fun _ _ p => ZerothHomotopy.sound (p.map f.hom.hom.continuous))
  map_id _ := by ext x; induction x; rfl
  map_comp _ _ := by ext x; induction x; rfl

/-- `ε(N(Bℤ))` has no `L^2_x` at its object: its level `([1],[0])` would be a point, while that of
`preL^2_x` is `ℤ`.
Catalogue: qt-def-the-l-hybrid-localization-l-l-x-x-at-an-object-x. -/
theorem isEmpty_hybridLocalization_two :
    IsEmpty (HybridLocalization 2 one_le_two extNerveBZ nerveBZPt) := by
  refine ⟨fun L => preLocalization_two_not_connected ?_⟩
  let F : NFoldSimplicialObject (0 + 2) DeltaGenerated.{0} ⥤ Type :=
    (evaluation _ _).obj indexOneZero ⋙ pi0DeltaGenerated
  have hF : (levelwiseWeakEquivalences.{0} (0 + 2)).IsInvertedBy F := fun _ _ f hf => by
    rw [isIso_iff_bijective]
    exact (hf indexOneZero).1
  let e : ZerothHomotopy (L.obj.obj indexOneZero) ≃
      ZerothHomotopy ((preLocalization 2 extNerveBZ nerveBZPt).obj indexOneZero) :=
    ((Localization.Construction.lift F hF).mapIso L.iso).toEquiv
  obtain ⟨hu⟩ := L.unique indexOneZero 1 Nat.one_lt_two rfl
  have : Subsingleton (ZerothHomotopy (L.obj.obj indexOneZero)) :=
    Quot.mk_surjective.subsingleton
  exact e.symm.injective.subsingleton

/-- The levels of the double classifying space `B²ℤ`: integers on pairs of edges, additive in
each edge, so `ℤ^(k₁ k₂)` at the level `(k₁, k₂)`. -/
def BiadditiveOnEdges (a : Fin (0 + 2) → SimplexCategoryᵒᵖ) : Type :=
  {F : Fin ((a 0).unop.len + 1) → Fin ((a 0).unop.len + 1) →
      Fin ((a 1).unop.len + 1) → Fin ((a 1).unop.len + 1) → ℤ //
    (∀ i j k p q, F i j p q + F j k p q = F i k p q) ∧
      ∀ i j p q r, F i j p q + F i j q r = F i j p r}

/-- The 2-fold Segal space `B²ℤ`: one object, one 1-morphism and the 2-morphisms `ℤ`. -/
noncomputable def doubleBZ : NFoldSimplicialObject (0 + 2) DeltaGenerated.{0} :=
  { obj := BiadditiveOnEdges
    map {_ b} φ := TypeCat.ofHom fun F => (⟨fun i j p q => F.1 ((φ 0).unop.toOrderHom i)
      ((φ 0).unop.toOrderHom j) ((φ 1).unop.toOrderHom p) ((φ 1).unop.toOrderHom q),
      fun _ _ _ _ _ => F.2.1 _ _ _ _ _, fun _ _ _ _ _ => F.2.2 _ _ _ _ _⟩ : BiadditiveOnEdges b)
    map_id _ := rfl
    map_comp _ _ := rfl : (Fin (0 + 2) → SimplexCategoryᵒᵖ) ⥤ Type } ⋙
    TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- `B²ℤ` is a point at the levels with an index `0`. -/
theorem biadditiveOnEdges_subsingleton {a : Fin (0 + 2) → SimplexCategoryᵒᵖ} {i : Fin (0 + 2)}
    (ha : (a i).unop.len = 0) : Subsingleton (BiadditiveOnEdges a) := by
  have key (F : BiadditiveOnEdges a) (s t p q) : F.1 s t p q = 0 := by
    match i, ha with
    | 0, ha =>
      have e : s = t := Fin.ext (by omega)
      have := F.2.1 t t t p q
      subst e
      omega
    | 1, ha =>
      have e : p = q := Fin.ext (by omega)
      have := F.2.2 s t q q q
      subst e
      omega
  exact ⟨fun F G => Subtype.ext (by funext s t p q; rw [key, key])⟩

/-- The object of `B²ℤ`. -/
def doubleBZPt : doubleBZ.obj fun _ => op ⦋0⦌ :=
  (⟨fun _ _ _ _ => 0, by simp, by simp⟩ : BiadditiveOnEdges fun _ => op ⦋0⦌)

/-- `B²ℤ` has an `L^2_x` at its object, so the case `l = 2` is inhabited; its level `([1],[1])` is
not a point, as `B²ℤ` has the 2-morphisms `ℤ` there.
Catalogue: qt-def-the-l-hybrid-localization-l-l-x-x-at-an-object-x. -/
theorem hybridLocalization_two_nonempty :
    Nonempty (HybridLocalization 2 one_le_two doubleBZ doubleBZPt) ∧
      ¬ Subsingleton (doubleBZ.obj fun _ => op ⦋1⦌) := by
  refine ⟨⟨preLocalization 2 doubleBZ doubleBZPt, fun a i _ ha => ?_, Iso.refl _⟩, fun h => ?_⟩
  · refine homotopyPullback_unique_of_subsingleton _ ?_
      (⟨fun _ _ _ _ => 0, by simp, by simp⟩ : BiadditiveOnEdges a) PUnit.unit
    rintro (_ | _ | _)
    · exact deltaGenerated_pi_subsingleton _ fun _ => deltaGenerated_pi_subsingleton _ fun _ =>
        biadditiveOnEdges_subsingleton (i := 0) rfl
    · exact biadditiveOnEdges_subsingleton ha
    · exact inferInstanceAs (Subsingleton PUnit)
  · let F : BiadditiveOnEdges fun _ => op ⦋1⦌ :=
      ⟨fun i j p q => ((j : ℤ) - i) * ((q : ℤ) - p), fun _ _ _ _ _ => by ring,
        fun _ _ _ _ _ => by ring⟩
    have h' : Subsingleton (BiadditiveOnEdges fun _ => op ⦋1⦌) := h
    have e := congrArg (fun G => G.1 0 1 0 1)
      (h'.elim F ⟨fun _ _ _ _ => 0, by simp, by simp⟩)
    simp [F] at e

/-- The multi-index `[1]` of a 1-fold object, on `0 + 1` coordinates. -/
abbrev indexOne : Fin (0 + 1) → SimplexCategoryᵒᵖ := ![op ⦋1⦌]

/-- The unit `N(Bℤ) → cosk^1_0` at `[1]`, in `TopCat`. -/
noncomputable abbrev nerveBZUnit :=
  (DeltaGenerated.deltaGeneratedToTop.map ((coskUnit 1 nerveBZ).app indexOne)).hom

/-- The point `nerveBZPt` pushed to `cosk^1_0` at `[1]`, in `TopCat`. -/
noncomputable abbrev nerveBZBase :=
  (TopCat.ofHom (ContinuousMap.const PUnit.{1} (nerveBZPt : nerveBZ.obj fun _ => op ⦋0⦌)) ≫
    DeltaGenerated.deltaGeneratedToTop.map (nerveBZ.map (fromZero indexOne)) ≫
      DeltaGenerated.deltaGeneratedToTop.map ((coskUnit 1 nerveBZ).app indexOne)).hom

/-- `cosk^1_0(N(Bℤ))` at `[1]` is a product of copies of `X_0 = *`. -/
theorem nerveBZ_cosk_eq : ∀ a b : (DeltaGenerated.deltaGeneratedToTop.obj
    (((coskeleton (m := 0) 1).obj (bottomTruncation 1 nerveBZ)).obj indexOne) : Type), a = b :=
  (deltaGenerated_pi_subsingleton _ fun _ => composableArrows_int_subsingleton rfl).elim

/-- The point of `preL^1_x(N(Bℤ))_{[1]}` over an arrow `y`, with constant path. -/
noncomputable def preLocNerveBZPt (y : ComposableArrows (SingleObj (Multiplicative ℤ)) 1) :
    ((preLocalization 1 nerveBZ nerveBZPt).obj indexOne : Type) :=
  show ContinuousMap.HomotopyPullback nerveBZUnit nerveBZBase from
    ⟨(ContinuousMap.const _ (nerveBZUnit y), y, PUnit.unit), rfl, nerveBZ_cosk_eq _ _⟩

/-- The projection of `preL^1_x(N(Bℤ))_{[1]}` to the arrow in `X_1 = ℤ`. -/
def preLocNerveBZProj (p : ((preLocalization 1 nerveBZ nerveBZPt).obj indexOne : Type)) :
    TopCat.discrete.obj (ComposableArrows (SingleObj (Multiplicative ℤ)) 1) :=
  (show ContinuousMap.HomotopyPullback nerveBZUnit nerveBZBase from p).1.2.1

/-- The projection to the discrete space of arrows is continuous. -/
theorem preLocNerveBZProj_continuous : Continuous preLocNerveBZProj := by
  have h1 : Continuous fun p : ContinuousMap.HomotopyPullback nerveBZUnit nerveBZBase =>
      p.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  exact (Topology.WithGeneratedByTopology.continuous_equiv (X := fun n : ℕ => Fin n → ℝ)
    (Y := TopCat.discrete.obj (ComposableArrows (SingleObj (Multiplicative ℤ)) 1))).comp
      (h1.comp (Topology.WithGeneratedByTopology.continuous_equiv (X := fun n : ℕ => Fin n → ℝ)
        (Y := ContinuousMap.HomotopyPullback nerveBZUnit nerveBZBase)))

/-- `preL^1_x(N(Bℤ))` at level `[1]` has more than one path component: the arrows `0 ≠ 1`. -/
theorem preLocalization_one_not_connected :
    ¬ Subsingleton (ZerothHomotopy ((preLocalization 1 nerveBZ nerveBZPt).obj indexOne)) := by
  intro h
  obtain ⟨γ⟩ := Quotient.exact (h.elim (ZerothHomotopy.mk (preLocNerveBZPt (nerveBZArrow 0)))
    (ZerothHomotopy.mk (preLocNerveBZPt (nerveBZArrow 1))))
  have : DiscreteTopology
      (TopCat.discrete.obj (ComposableArrows (SingleObj (Multiplicative ℤ)) 1)) := ⟨rfl⟩
  have hc := PreconnectedSpace.constant inferInstance
    (preLocNerveBZProj_continuous.comp γ.continuous) (x := (0 : unitInterval)) (y := 1)
  simp only [Function.comp_apply, Path.source, Path.target] at hc
  have e : nerveBZArrow 0 = nerveBZArrow 1 := hc
  exact absurd (congrArg (fun F : ComposableArrows (SingleObj (Multiplicative ℤ)) 1 =>
    Multiplicative.toAdd (F.map' 0 1)) e) (by decide)

/-- Test instance (Calaque–Scheimbauer Lemma 3.31 at `l = 1`, `X = N(Bℤ)`):
`Ω¹_x(L¹_x X) ≃ Ω¹_x X = ℤ`, so every `L¹_x(N(Bℤ))` keeps the two path components `0 ≠ 1` at
level `[1]`. Fails for an `L` (or `preL`) that trivialises the levels above `l`.
Catalogue: qt-def-the-l-hybrid-localization-l-l-x-x-at-an-object-x. -/
theorem hybridLocalization_one_not_connected
    (L : HybridLocalization 1 le_rfl nerveBZ nerveBZPt) :
    ¬ Subsingleton (ZerothHomotopy (L.obj.obj indexOne)) := by
  intro h
  let F : NFoldSimplicialObject (0 + 1) DeltaGenerated.{0} ⥤ Type :=
    (evaluation _ _).obj indexOne ⋙ pi0DeltaGenerated
  have hF : (levelwiseWeakEquivalences.{0} (0 + 1)).IsInvertedBy F := fun _ _ f hf => by
    rw [isIso_iff_bijective]
    exact (hf indexOne).1
  let e : ZerothHomotopy (L.obj.obj indexOne) ≃
      ZerothHomotopy ((preLocalization 1 nerveBZ nerveBZPt).obj indexOne) :=
    ((Localization.Construction.lift F hF).mapIso L.iso).toEquiv
  exact preLocalization_one_not_connected ⟨fun p q => e.symm.injective (h.elim _ _)⟩

/-- Agreement of Mathlib's `IsCofiltered` with Schommer-Pries, Definition 3.20: `D` is cofiltered
iff (1) `D` is non-empty, (2) any two objects `d₁, d₂` admit `d₃` with maps `d₃ ⟶ d₁`,
`d₃ ⟶ d₂`, and (3) any parallel pair `f, g : d₂ ⟶ d₁` is equalised by some `h : d₃ ⟶ d₂`.
Catalogue: qt-def-cofiltered-category. -/
theorem isCofiltered_agreement (D : Type*) [Category D] :
    IsCofiltered D ↔ Nonempty D ∧
      (∀ d₁ d₂ : D, ∃ (d₃ : D) (_ : d₃ ⟶ d₁) (_ : d₃ ⟶ d₂), True) ∧
      ∀ ⦃d₂ d₁ : D⦄ (f g : d₂ ⟶ d₁), ∃ (d₃ : D) (h : d₃ ⟶ d₂), h ≫ f = h ≫ g := by
  constructor
  · intro _
    exact ⟨IsCofiltered.nonempty, IsCofilteredOrEmpty.cone_objs, IsCofilteredOrEmpty.cone_maps⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have : IsCofilteredOrEmpty D := ⟨h₂, h₃⟩
    exact IsCofiltered.mk

/-- The first form of Schommer-Pries, Definition 3.20: `D` is cofiltered iff every finite
diagram in `D` has a cone.
Catalogue: qt-def-cofiltered-category. -/
theorem isCofiltered_iff_finite_cone (D : Type) [Category D] :
    IsCofiltered D ↔ ∀ {J : Type} [SmallCategory J] [FinCategory J] (F : J ⥤ D),
      Nonempty (Cone F) :=
  IsCofiltered.iff_cone_nonempty D

/-- Agreement of `SimplicialObject.fatGeometricRealization` with the source's fat realization
`‖X‖ = ∫^{[n] ∈ Δ_inj} X_n × Δ^n` (coend over the injective maps only), and hence `‖X‖` depends
only on the restriction of `X` to `Δ_inj`: the degeneracies of `X` play no role.
Catalogue: qt-con-fat-geometric-realization. -/
theorem fatGeometricRealization_agreement (X : SimplicialObject TopCat.{u}) :
    SimplicialObject.fatGeometricRealization.obj X =
        coend ((SimplexCategory.realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj
          (SemiSimplexCategory.toSimplexCategory.op ⋙ X)) ∧
      ∀ Y : SimplicialObject TopCat.{u},
        SemiSimplexCategory.toSimplexCategory.op ⋙ Y =
            SemiSimplexCategory.toSimplexCategory.op ⋙ X →
          SimplicialObject.fatGeometricRealization.obj Y =
            SimplicialObject.fatGeometricRealization.obj X :=
  ⟨rfl, fun _ h => congrArg (fun Z : SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u} => coend
    ((SimplexCategory.realizationBifunctor SemiSimplexCategory.toSimplexCategory).obj Z)) h⟩

end CategoryTheory.NFoldSimplicialObject
