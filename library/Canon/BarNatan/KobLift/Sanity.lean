/-
Tests for the extension of an additive functor on `Cob³/l` to formal complexes.
-/
import Canon.BarNatan.KobLift
import Canon.BarNatan.KhovanovHomology
import Canon.BarNatan.Cob3.Sanity
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Double
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Tests for the extension of a functor `Cob³/l → A` to `Kob → Kom(A)`

The extension to `Mat(Cob³/l)` sends a formal direct sum to the direct sum of the values of the
functor, a zero object when there are no summands, and a matrix to the morphism with the values
of its entries as components; on a single smoothing it gives back the functor.  The extension to
complexes has these direct sums as chain objects and these morphisms as differentials and as
components of the chain maps, it sends homotopic chain maps to homotopic chain maps, and its
homology is `BarNatan.homology`.  A smoothing placed in one degree is sent to the value of the
functor placed in that degree, the formal direct sum without summands to zero, and a formal
direct sum of two objects to the direct sum of the two values.  For the functor of the morphisms
out of the empty smoothing, to the abelian groups, that value is not zero.  A complex with two
terms `X ⟶ Y` is sent to the complex `F(X) ⟶ F(Y)` with the value of the functor on its
differential as differential, and a complex with a matrix between two formal direct sums as
differential to a complex whose differential has the values of the functor on the entries as
components: the image is acyclic when the differential is invertible, and for the functor of
the morphisms out of the empty smoothing the image of the identity of the empty smoothing is
not zero.
-/

namespace BarNatan

namespace KobLiftSanity

open CategoryTheory Limits Cob3Sanity

variable {k : ℕ} {A : Type 1} [Category.{0} A] [Abelian A]

/-- An abelian category has finite direct sums. -/
local instance hasFiniteBiproducts : HasFiniteBiproducts A :=
  Abelian.hasFiniteBiproducts

variable (F : Cob3l k ⥤ A) [F.Additive]

/-! ### The extension to formal direct sums -/

/-- A formal direct sum `O₁ ⊕ ⋯ ⊕ Oₙ` is sent to the direct sum `F(O₁) ⊕ ⋯ ⊕ F(Oₙ)`. -/
theorem lift_obj (M : Mat_ (Cob3l k)) : (Mat_.lift F).obj M = ⨁ fun j => F.obj (M.X j) :=
  rfl

/-- The formal direct sum without summands is sent to a zero object. -/
theorem isZero_lift_obj (M : Mat_ (Cob3l k)) [IsEmpty M.ι] : IsZero ((Mat_.lift F).obj M) := by
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext' _ _ fun j => isEmptyElim j

/-- A matrix `(f_ij)` is sent to the morphism between the direct sums with the components
`F(f_ij)`. -/
theorem ι_lift_map_π {M N : Mat_ (Cob3l k)} (f : M ⟶ N) (a : M.ι) (b : N.ι) :
    biproduct.ι (fun j => F.obj (M.X j)) a ≫ (Mat_.lift F).map f ≫
      biproduct.π (fun j => F.obj (N.X j)) b = F.map (f a b) :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ biproduct.π (fun j => F.obj (N.X j)) b)
      (biproduct.ι_matrix (fun i j => F.map (f i j)) a))).trans
    (biproduct.lift_π (fun j => F.map (f a j)) b)

/-- On a single smoothing the extension gives back the functor. -/
theorem nonempty_lift_embedding_iso (X : Cob3l k) :
    Nonempty ((Mat_.lift F).obj ((Mat_.embedding (Cob3l k)).obj X) ≅ F.obj X) :=
  ⟨(Mat_.embeddingLiftIso F).app X⟩

/-! ### The extension to complexes -/

/-- The chain objects of the image of a complex are the images of its chain objects. -/
theorem kobLift_obj_X (K : Kom (Mat_ (Cob3l k))) (i : ℤ) :
    ((kobLift F).obj K).obj.X i = (Mat_.lift F).obj (K.obj.X i) :=
  rfl

/-- The differentials of the image of a complex are the images of its differentials. -/
theorem kobLift_obj_d (K : Kom (Mat_ (Cob3l k))) (i j : ℤ) :
    ((kobLift F).obj K).obj.d i j = (Mat_.lift F).map (K.obj.d i j) :=
  rfl

/-- The components of the image of a morphism of complexes are the images of its components. -/
theorem kobLift_map_f {K L : Kom (Mat_ (Cob3l k))} (f : K ⟶ L) (i : ℤ) :
    ((kobLift F).map f).hom.f i = (Mat_.lift F).map (f.hom.f i) :=
  rfl

/-- Homotopic morphisms of complexes have homotopic images. -/
theorem nonempty_homotopy_kobLift_map {K L : Kom (Mat_ (Cob3l k))} (f g : K ⟶ L)
    (h : Homotopy f.hom g.hom) :
    Nonempty (Homotopy ((kobLift F).map f).hom ((kobLift F).map g).hom) :=
  ⟨(Mat_.lift F).mapHomotopy h⟩

/-! ### The link with the homology of a formal complex -/

/-- The homology of a formal complex under `F` is the homology of its image under the
extension. -/
theorem homology_obj (K : Kom (Mat_ (Cob3l k))) (i : ℤ) :
    (homology F i).obj ((KomH.quotient (Mat_ (Cob3l k))).obj K) =
      ((kobLift F).obj K).obj.homology i :=
  rfl

/-- The map induced on homology by a morphism of formal complexes is the map induced by its
image under the extension. -/
theorem homology_map {K L : Kom (Mat_ (Cob3l k))} (f : K ⟶ L) (i : ℤ) :
    (homology F i).map ((KomH.quotient (Mat_ (Cob3l k))).map f) =
      HomologicalComplex.homologyMap ((kobLift F).map f).hom i :=
  rfl

/-! ### A smoothing placed in one degree -/

/-- The complex with the object `X` of `Cob³/l` in degree `n` and zero elsewhere. -/
noncomputable def single (X : Cob3l k) (n : ℤ) : Kom (Mat_ (Cob3l k)) :=
  ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj ((Mat_.embedding (Cob3l k)).obj X),
    n, n, fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n _ i
      (by rcases hi with hi | hi <;> omega)⟩

/-- The image of a smoothing placed in degree `n` has the value of the functor in degree `n`. -/
theorem nonempty_kobLift_single_X_iso (X : Cob3l k) (n : ℤ) :
    Nonempty (((kobLift F).obj (single X n)).obj.X n ≅ F.obj X) :=
  ⟨(Mat_.lift F).mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n
    ((Mat_.embedding (Cob3l k)).obj X)) ≪≫ (Mat_.embeddingLiftIso F).app X⟩

/-- The image of a smoothing placed in degree `n` is zero in the other degrees. -/
theorem isZero_kobLift_single_X (X : Cob3l k) (n i : ℤ) (hi : i ≠ n) :
    IsZero (((kobLift F).obj (single X n)).obj.X i) :=
  (Mat_.lift F).map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n _ i hi)

/-- The image of a smoothing placed in degree `n` vanishes in degree `n` exactly when the value
of the functor on the smoothing is zero. -/
theorem isZero_kobLift_single_X_iff (X : Cob3l k) (n : ℤ) :
    IsZero (((kobLift F).obj (single X n)).obj.X n) ↔ IsZero (F.obj X) := by
  obtain ⟨e⟩ := nonempty_kobLift_single_X_iso F X n
  exact ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩

/-! ### Formal direct sums in a complex -/

/-- The complex with the formal direct sum `M` in degree `n` and zero elsewhere. -/
noncomputable def singleSum (M : Mat_ (Cob3l k)) (n : ℤ) : Kom (Mat_ (Cob3l k)) :=
  ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M, n, n,
    fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n _ i
      (by rcases hi with hi | hi <;> omega)⟩

/-- The formal direct sum without summands, placed in degree `n`, is sent to a complex that is
zero in degree `n`. -/
theorem isZero_kobLift_singleSum_X (M : Mat_ (Cob3l k)) [IsEmpty M.ι] (n : ℤ) :
    IsZero (((kobLift F).obj (singleSum M n)).obj.X n) :=
  (isZero_lift_obj F M).of_iso
    ((Mat_.lift F).mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n M))

/-- The formal direct sum `X ⊕ Y` of two objects, placed in degree `n`, is sent to a complex
whose chain object in degree `n` is the direct sum `F(X) ⊕ F(Y)`. -/
theorem nonempty_kobLift_singleSum_X_iso (X Y : Cob3l k) (n : ℤ) :
    Nonempty (((kobLift F).obj (singleSum ⟨Bool, fun b => cond b X Y⟩ n)).obj.X n ≅
      F.obj X ⊞ F.obj Y) := by
  let f : Bool → A := fun b => F.obj (cond b X Y)
  let e : (⨁ f) ≅ F.obj X ⊞ F.obj Y :=
    { hom := biprod.lift (biproduct.π f true) (biproduct.π f false)
      inv := biprod.desc (biproduct.ι f true) (biproduct.ι f false)
      hom_inv_id := by
        rw [biprod.lift_desc, ← biproduct.total (f := f), Fintype.sum_bool]
      inv_hom_id := by
        ext <;> simp [f] }
  exact ⟨(Mat_.lift F).mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n
    (⟨Bool, fun b => cond b X Y⟩ : Mat_ (Cob3l k))) ≪≫ e⟩

/-! ### The functor of the morphisms out of the empty smoothing -/

/-- The functor of the morphisms out of the empty smoothing, with values in the abelian
groups: the image of the empty smoothing placed in degree `n` is not zero in degree `n`. -/
theorem not_isZero_kobLift_single_X (n : ℤ) :
    ¬ IsZero (((kobLift ((linearCoyoneda ℤ (Cob3l 0)).obj
      (Opposite.op (Cob3l.of (loops 0))))).obj (single (Cob3l.of (loops 0)) n)).obj.X n) := by
  rw [isZero_kobLift_single_X_iff]
  intro h
  have h₁ : (𝟙 (Cob3l.of (loops 0)) : Cob3l.of (loops 0) ⟶ Cob3l.of (loops 0)) = 0 :=
    (ModuleCat.isZero_iff_subsingleton.1 h).elim _ _
  exact one_ne_zero ((zsmul_id_eq_zero_iff 1).1 ((one_smul ℤ _).trans h₁))

/-! ### A complex with a differential -/

/-- The formal complex with the object `X` of `Cob³/l` in degree `0`, the object `Y` in degree
`1` and the morphism `f` as its only differential. -/
noncomputable def twoTerm {X Y : Cob3l k} (f : X ⟶ Y) : Kom (Mat_ (Cob3l k)) :=
  ⟨HomologicalComplex.double ((Mat_.embedding (Cob3l k)).map f)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    0, 1, fun i hi => HomologicalComplex.isZero_double_X _ _ i (by omega) (by omega)⟩

/-- **The image of a two-term complex**: the complex `X ⟶ Y` with the differential `f` is sent
to a complex with `F(X)` in degree `0`, with `F(Y)` in degree `1` and with `F(f)` as the
differential between them. -/
theorem kobLift_twoTerm_d {X Y : Cob3l k} (f : X ⟶ Y) :
    ∃ (e₀ : ((kobLift F).obj (twoTerm f)).obj.X 0 ≅ F.obj X)
      (e₁ : ((kobLift F).obj (twoTerm f)).obj.X 1 ≅ F.obj Y),
      ((kobLift F).obj (twoTerm f)).obj.d 0 1 = e₀.hom ≫ F.map f ≫ e₁.inv := by
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := rfl
  have hne : (0 : ℤ) ≠ 1 := zero_ne_one
  let D := HomologicalComplex.double ((Mat_.embedding (Cob3l k)).map f) h01
  let a₀ : (Mat_.lift F).obj (D.X 0) ≅ F.obj X :=
    (Mat_.lift F).mapIso (HomologicalComplex.doubleXIso₀ _ h01) ≪≫
      (Mat_.embeddingLiftIso F).app X
  let a₁ : (Mat_.lift F).obj (D.X 1) ≅ F.obj Y :=
    (Mat_.lift F).mapIso (HomologicalComplex.doubleXIso₁ _ h01 hne) ≪≫
      (Mat_.embeddingLiftIso F).app Y
  have w : (Mat_.lift F).map (D.d 0 1) ≫ a₁.hom = a₀.hom ≫ F.map f := by
    have hn : (Mat_.lift F).map ((Mat_.embedding (Cob3l k)).map f) ≫
        (Mat_.embeddingLiftIso F).hom.app Y = (Mat_.embeddingLiftIso F).hom.app X ≫ F.map f :=
      (Mat_.embeddingLiftIso F).hom.naturality f
    have hd : D.d 0 1 = (HomologicalComplex.doubleXIso₀ _ h01).hom ≫
        (Mat_.embedding (Cob3l k)).map f ≫ (HomologicalComplex.doubleXIso₁ _ h01 hne).inv :=
      HomologicalComplex.double_d _ h01 hne
    rw [hd]
    simp only [a₀, a₁, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp,
      Category.assoc, Iso.map_inv_hom_id_assoc, hn]
  exact ⟨a₀, a₁, ((Iso.eq_comp_inv a₁).2 w).trans (Category.assoc _ _ _)⟩

/-- The formal complex with the formal direct sum `M` in degree `0`, the formal direct sum `N`
in degree `1` and the matrix `f` of morphisms of `Cob³/l` as its only differential. -/
noncomputable def twoTermSum {M N : Mat_ (Cob3l k)} (f : M ⟶ N) : Kom (Mat_ (Cob3l k)) :=
  ⟨HomologicalComplex.double f (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    0, 1, fun i hi => HomologicalComplex.isZero_double_X _ _ i (by omega) (by omega)⟩

/-- **The image of a matrix placed as a differential**: the complex `M ⟶ N` of two formal
direct sums with the matrix `(f_ab)` as differential is sent to a complex with the direct sum
of the `F(M_a)` in degree `0`, with the direct sum of the `F(N_b)` in degree `1`, and with a
differential whose component from the summand `F(M_a)` to the summand `F(N_b)` is `F(f_ab)`,
for all rows and columns of the matrix. -/
theorem kobLift_twoTermSum_d {M N : Mat_ (Cob3l k)} (f : M ⟶ N) :
    ∃ (e₀ : ((kobLift F).obj (twoTermSum f)).obj.X 0 ≅ ⨁ fun a => F.obj (M.X a))
      (e₁ : ((kobLift F).obj (twoTermSum f)).obj.X 1 ≅ ⨁ fun b => F.obj (N.X b)),
      ∀ a b, biproduct.ι (fun a => F.obj (M.X a)) a ≫ e₀.inv ≫
        ((kobLift F).obj (twoTermSum f)).obj.d 0 1 ≫ e₁.hom ≫
          biproduct.π (fun b => F.obj (N.X b)) b = F.map (f a b) := by
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := rfl
  have hne : (0 : ℤ) ≠ 1 := zero_ne_one
  let D := HomologicalComplex.double f h01
  let a₀ : (Mat_.lift F).obj (D.X 0) ≅ (Mat_.lift F).obj M :=
    (Mat_.lift F).mapIso (HomologicalComplex.doubleXIso₀ _ h01)
  let a₁ : (Mat_.lift F).obj (D.X 1) ≅ (Mat_.lift F).obj N :=
    (Mat_.lift F).mapIso (HomologicalComplex.doubleXIso₁ _ h01 hne)
  have w : ∀ {Z : A} (p : (Mat_.lift F).obj N ⟶ Z),
      a₀.inv ≫ (Mat_.lift F).map (D.d 0 1) ≫ a₁.hom ≫ p = (Mat_.lift F).map f ≫ p := by
    intro Z p
    have hd : D.d 0 1 = (HomologicalComplex.doubleXIso₀ _ h01).hom ≫ f ≫
        (HomologicalComplex.doubleXIso₁ _ h01 hne).inv :=
      HomologicalComplex.double_d _ h01 hne
    rw [hd]
    simp only [a₀, a₁, Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp,
      Category.assoc, Iso.map_inv_hom_id_assoc]
  exact ⟨a₀, a₁, fun a b => (congrArg (biproduct.ι (fun a => F.obj (M.X a)) a ≫ ·)
    (w (biproduct.π (fun b => F.obj (N.X b)) b))).trans (ι_lift_map_π F f a b)⟩

/-- The differential of the image of the two-term complex `X ⟶ Y` is zero exactly when the
value of the functor on its differential is zero. -/
theorem kobLift_twoTerm_d_eq_zero_iff {X Y : Cob3l k} (f : X ⟶ Y) :
    ((kobLift F).obj (twoTerm f)).obj.d 0 1 = 0 ↔ F.map f = 0 := by
  obtain ⟨e₀, e₁, h⟩ := kobLift_twoTerm_d F f
  rw [h]
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, zero_comp, comp_zero]⟩
  have h1 : F.map f = e₀.inv ≫ (e₀.hom ≫ F.map f ≫ e₁.inv) ≫ e₁.hom := by simp
  rw [h1, h0, zero_comp, comp_zero]

/-- **A complex with an invertible differential has an acyclic image**: when `f` is an
isomorphism, the differential of the image of the two-term complex `X ⟶ Y` is an isomorphism
and the homology of the image vanishes in the degrees `0` and `1`. -/
theorem isZero_homology_kobLift_twoTerm {X Y : Cob3l k} (f : X ⟶ Y) [IsIso f] :
    IsIso (((kobLift F).obj (twoTerm f)).obj.d 0 1) ∧
      IsZero (((kobLift F).obj (twoTerm f)).obj.homology 0) ∧
      IsZero (((kobLift F).obj (twoTerm f)).obj.homology 1) := by
  obtain ⟨e₀, e₁, h⟩ := kobLift_twoTerm_d F f
  have hiso : IsIso (((kobLift F).obj (twoTerm f)).obj.d 0 1) := by
    rw [h]
    infer_instance
  let K := ((kobLift F).obj (twoTerm f)).obj
  have hz : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero (K.X i) := fun i h0 h1 =>
    (Mat_.lift F).map_isZero (HomologicalComplex.isZero_double_X _
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) i h0 h1)
  refine ⟨hiso, ?_, ?_⟩
  · refine (K.exactAt_iff_isZero_homology 0).1 ((K.exactAt_iff' (-1) 0 1 (by simp) (by simp)).2 ?_)
    have hf : (K.sc' (-1) 0 1).f = 0 := (hz (-1) (by decide) (by decide)).eq_of_src _ _
    exact (ShortComplex.exact_iff_mono _ hf).2 (inferInstanceAs (Mono (K.d 0 1)))
  · refine (K.exactAt_iff_isZero_homology 1).1 ((K.exactAt_iff' 0 1 2 (by simp) (by simp)).2 ?_)
    have hg : (K.sc' 0 1 2).g = 0 := (hz 2 (by decide) (by decide)).eq_of_tgt _ _
    exact (ShortComplex.exact_iff_epi _ hg).2 (inferInstanceAs (Epi (K.d 0 1)))

/-- For the functor of the morphisms out of the empty smoothing, the image of the complex with
the empty smoothing in the degrees `0` and `1` and the identity as differential has a
differential that is not zero. -/
theorem kobLift_twoTerm_d_ne_zero :
    ((kobLift ((linearCoyoneda ℤ (Cob3l 0)).obj (Opposite.op (Cob3l.of (loops 0))))).obj
      (twoTerm (𝟙 (Cob3l.of (loops 0))))).obj.d 0 1 ≠ 0 := by
  rw [Ne, kobLift_twoTerm_d_eq_zero_iff, CategoryTheory.Functor.map_id]
  intro h
  have hz : IsZero (((linearCoyoneda ℤ (Cob3l 0)).obj (Opposite.op (Cob3l.of (loops 0)))).obj
      (Cob3l.of (loops 0))) := (IsZero.iff_id_eq_zero _).2 h
  have h₁ : (𝟙 (Cob3l.of (loops 0)) : Cob3l.of (loops 0) ⟶ Cob3l.of (loops 0)) = 0 :=
    (ModuleCat.isZero_iff_subsingleton.1 hz).elim _ _
  exact one_ne_zero ((zsmul_id_eq_zero_iff 1).1 ((one_smul ℤ _).trans h₁))

end KobLiftSanity

end BarNatan
