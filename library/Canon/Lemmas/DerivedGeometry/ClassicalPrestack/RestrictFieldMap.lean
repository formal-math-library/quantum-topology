import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictField

/-!
# Morphisms to the restriction of a prestack to the algebras over an algebra

Let `V` be a prestack in groupoids on `k`-algebras and `K` an algebra over `k`.  The restriction of
`V` to `K`-algebras is the pullback of `V` along restriction of scalars: a morphism to it is a
functor of points over restriction of scalars.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.toRestrictField F w`: the morphism of a functor of points.
* `DerivedGeometry.ClassicalPrestack.homToRestrictField t`: the 2-morphism of a transformation.
* `DerivedGeometry.ClassicalPrestack.restrictFieldMap K F`: the restriction of a morphism.

## Main results

* `DerivedGeometry.ClassicalPrestack.eq_of_comp_forgetScalars`: morphisms to the restriction are
  determined by their functors of points.
* `LanglandsStatement.StackLine.restrictFieldPullback`: inverse images of lines restrict.
-/

universe u

open CategoryTheory CommAlgCat

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]

section Scalars

variable {A A' B B' : CommAlgCat.{u} k} {s : K →ₐ[k] A}

/-- Scalars along equal algebras. -/
theorem comp_eqToHom_comp (h : A = B) (h' : A' = B') {s' : K →ₐ[k] A'} {g : A ⟶ A'} {g' : B ⟶ B'}
    (hg : g' = eqToHom h.symm ≫ g ≫ eqToHom h') (w : g.hom.comp s = s') :
    g'.hom.comp ((eqToHom h).hom.comp s) = (eqToHom h').hom.comp s' := by
  subst h h' w hg
  rfl

/-- Scalars with equal algebras over `K` agree along the equality of the algebras over `k`. -/
theorem eqToHom_comp_eq {t : K →ₐ[k] B} (h : ofScalars s = ofScalars t) (e : A = B) :
    (eqToHom e).hom.comp s = t := by
  subst e
  have h' : s.toRingHom.toAlgebra = t.toRingHom.toAlgebra := by
    injection h
  ext x
  exact congrArg (fun a : Algebra K A => a.algebraMap x) h'

/-- Equal algebras over `K` are identified as those over `k`. -/
theorem eqToHom_ofScalars_apply {t : K →ₐ[k] B} (h : ofScalars s = ofScalars t) (e : A = B)
    (x : A) : (eqToHom h).hom x = (eqToHom e).hom x := by
  obtain rfl := eqToHom_comp_eq h e
  subst e
  rfl

/-- Equal structures of an algebra are identified by the identity. -/
private theorem eqToHom_of_apply {R : Type u} [CommRing R] {S : Type u} [CommRing S]
    {α β : Algebra R S} (e : α = β) (h : @CommAlgCat.of R _ S _ α = @CommAlgCat.of R _ S _ β)
    (x : S) : (eqToHom h).hom x = x := by
  subst e
  rfl

private theorem algebra_eq_compHom (s : K →ₐ[k] A) :
    A.algebra = (let := s.toRingHom.toAlgebra; Algebra.compHom A (algebraMap k K)) :=
  Algebra.algebra_ext _ _ fun x => (s.commutes x).symm

/-- The algebra over `k` under one with scalars in `K`. -/
theorem eq_restrictScalars_ofScalars (s : K →ₐ[k] A) :
    A = (restrictScalarsAlgebraMap k K).obj (ofScalars s) :=
  congrArg (fun a => @CommAlgCat.of k _ A _ a) (algebra_eq_compHom s)

theorem eqToHom_restrictScalars_ofScalars_apply (s : K →ₐ[k] A) (x : A) :
    (eqToHom (eq_restrictScalars_ofScalars s)).hom x = x :=
  eqToHom_of_apply (algebra_eq_compHom s) _ x

variable (k) in
/-- The scalars of an algebra over `K`. -/
def scalarsOf (R : CommAlgCat.{u} K) : K →ₐ[k] (restrictScalarsAlgebraMap k K).obj R :=
  letI : Algebra k R := Algebra.compHom R (algebraMap k K)
  { algebraMap K R with commutes' := fun _ => rfl }

variable {R S : CommAlgCat.{u} K}

theorem map_comp_scalarsOf (f : R ⟶ S) :
    ((restrictScalarsAlgebraMap k K).map f).hom.comp (scalarsOf k R) = scalarsOf k S := by
  ext x
  exact f.hom.commutes x

private theorem toAlgebra_scalarsOf (R : CommAlgCat.{u} K) :
    ((eqToHom (Eq.refl ((restrictScalarsAlgebraMap k K).obj R))).hom.comp
      (scalarsOf k R)).toRingHom.toAlgebra = R.algebra :=
  Algebra.algebra_ext _ _ fun _ => rfl

/-- An algebra over `K` is given by its scalars. -/
theorem ofScalars_scalarsOf (h : B = (restrictScalarsAlgebraMap k K).obj R) :
    ofScalars ((eqToHom h.symm).hom.comp (scalarsOf k R)) = R := by
  subst h
  exact congrArg (fun a => @CommAlgCat.of K _ R _ a) (toAlgebra_scalarsOf R)

theorem eqToHom_ofScalars_scalarsOf_apply (h : B = (restrictScalarsAlgebraMap k K).obj R) (x : B) :
    (eqToHom (ofScalars_scalarsOf h)).hom x = (eqToHom h).hom x := by
  subst h
  exact eqToHom_of_apply (toAlgebra_scalarsOf R) _ x

end Scalars

variable {V W : ClassicalPrestack k} {Y : ClassicalPrestack K}

/-- Points with scalars are equal if the points and the algebras are. -/
theorem ScalarPoint.eq_of_point {P Q : ScalarPoint K V} (h : P.point = Q.point)
    (h' : ofScalars P.scalars = ofScalars Q.scalars) : P = Q := by
  obtain ⟨p, s⟩ := P
  obtain ⟨q, t⟩ := Q
  obtain rfl : p = q := h
  obtain rfl : s = t := eqToHom_comp_eq h' rfl
  rfl

/-- The points under the points with scalars. -/
def forgetScalars (V : ClassicalPrestack k) : (V.restrictField K).obj ⥤ V.obj where
  obj (P : ScalarPoint K V) := P.point
  map {P Q : ScalarPoint K V} (φ : P ⟶ Q) := φ.hom

theorem forgetScalars_comp (V : ClassicalPrestack k) :
    forgetScalars V ⋙ V.p = (V.restrictField K).p ⋙ restrictScalarsAlgebraMap k K := by
  refine CategoryTheory.Functor.ext
    (fun (P : ScalarPoint K V) => eq_restrictScalars_ofScalars P.scalars)
    fun (P Q : ScalarPoint K V) (φ : P ⟶ Q) => ?_
  rw [← Category.assoc, ← IsIso.comp_inv_eq, inv_eqToHom]
  ext x
  exact (eqToHom_restrictScalars_ofScalars_apply Q.scalars _).trans
    (congrArg (V.p.map φ.hom).hom (eqToHom_restrictScalars_ofScalars_apply P.scalars x).symm)

/-- A functor of points over restriction of scalars, as a morphism to the restriction. -/
def toRestrictField (F : Y.obj ⥤ V.obj) (w : F ⋙ V.p = Y.p ⋙ restrictScalarsAlgebraMap k K) :
    Y.toBasedCategory ⥤ᵇ (V.restrictField K).toBasedCategory where
  obj y := (⟨F.obj y, (eqToHom (Functor.congr_obj w y).symm).hom.comp (scalarsOf k (Y.p.obj y))⟩ :
    ScalarPoint K V)
  map {y z} φ := ScalarPoint.Hom.mk (F.map φ) (comp_eqToHom_comp (Functor.congr_obj w y).symm
    (Functor.congr_obj w z).symm (Functor.congr_hom w φ) (map_comp_scalarsOf (Y.p.map φ)))
  map_id y := ScalarPoint.Hom.ext (F.map_id y)
  map_comp φ ψ := ScalarPoint.Hom.ext (F.map_comp φ ψ)
  w := by
    refine CategoryTheory.Functor.ext (fun y => ofScalars_scalarsOf (Functor.congr_obj w y))
      fun y z φ => ?_
    rw [← Category.assoc, ← IsIso.comp_inv_eq, inv_eqToHom]
    ext x
    refine (eqToHom_ofScalars_scalarsOf_apply (Functor.congr_obj w z) _).trans (Eq.trans ?_
      (congrArg (Y.p.map φ).hom (eqToHom_ofScalars_scalarsOf_apply (Functor.congr_obj w y) x)).symm)
    have h : V.p.map (F.map φ) ≫ eqToHom (Functor.congr_obj w z) =
        eqToHom (Functor.congr_obj w y) ≫ (restrictScalarsAlgebraMap k K).map (Y.p.map φ) := by
      have := Functor.congr_hom w φ
      simp only [Functor.comp_map] at this
      rw [this]
      simp
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x

theorem toRestrictField_comp_forgetScalars (F : Y.obj ⥤ V.obj)
    (w : F ⋙ V.p = Y.p ⋙ restrictScalarsAlgebraMap k K) :
    (toRestrictField F w).toFunctor ⋙ forgetScalars V = F :=
  rfl

variable {F G : Y.toBasedCategory ⥤ᵇ (V.restrictField K).toBasedCategory}

/-- **Morphisms to the restriction are determined by their functors of points.** -/
theorem eq_of_comp_forgetScalars
    (h : F.toFunctor ⋙ forgetScalars V = G.toFunctor ⋙ forgetScalars V) : F = G := by
  have e (y : Y.obj) : F.obj y = G.obj y := ScalarPoint.eq_of_point (Functor.congr_obj h y)
    ((F.w_obj y).trans (G.w_obj y).symm)
  have key : F.toFunctor = G.toFunctor := by
    refine CategoryTheory.Functor.ext e fun y z φ => ScalarPoint.Hom.ext ?_
    refine (Functor.congr_hom h φ).trans (Eq.symm ?_)
    change (forgetScalars V).map (eqToHom (e y) ≫ G.map φ ≫ eqToHom (e z).symm) = _
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    rfl
  obtain ⟨F, _⟩ := F
  obtain ⟨G, _⟩ := G
  obtain rfl : F = G := key
  rfl

/-- A morphism of points over an identity lies over the equality of their algebras. -/
theorem exists_map_eq_eqToHom {a b : V.obj} {S : CommAlgCat.{u} k} (φ : a ⟶ b)
    (h : V.p.IsHomLift (𝟙 S) φ) : ∃ e : V.p.obj a = V.p.obj b, V.p.map φ = eqToHom e :=
  ⟨(IsHomLift.domain_eq V.p (𝟙 S) φ).trans (IsHomLift.codomain_eq V.p (𝟙 S) φ).symm, by
    rw [IsHomLift.fac' V.p (𝟙 S) φ]
    simp⟩

/-- A transformation of functors of points over the equalities of algebras, as a 2-morphism to the
restriction. -/
def homToRestrictField (t : F.toFunctor ⋙ forgetScalars V ⟶ G.toFunctor ⋙ forgetScalars V)
    (ht : ∀ y, ∃ e, V.p.map (t.app y) = eqToHom e) : F ⟶ G :=
  have h (y : Y.obj) : ofScalars (F.obj y : ScalarPoint K V).scalars =
      ofScalars (G.obj y : ScalarPoint K V).scalars := (F.w_obj y).trans (G.w_obj y).symm
  { toNatTrans :=
    { app y := ScalarPoint.Hom.mk (t.app y) (by
        obtain ⟨e, he⟩ := ht y
        exact (congrArg (fun z : V.p.obj (F.obj y : ScalarPoint K V).point ⟶
          V.p.obj (G.obj y : ScalarPoint K V).point =>
            z.hom.comp (F.obj y : ScalarPoint K V).scalars) he).trans (eqToHom_comp_eq (h y) e))
      naturality {_ _} φ := ScalarPoint.Hom.ext (t.naturality φ) }
    isHomLift' := fun y => IsHomLift.of_fac' _ _ _ (F.w_obj y) (G.w_obj y) (by
      obtain ⟨e, he⟩ := ht y
      rw [Category.id_comp, eqToHom_trans]
      ext x
      exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he) x).trans
        (eqToHom_ofScalars_apply (h y) e x).symm) }

variable (K) in
/-- The restriction of a morphism of prestacks. -/
def restrictFieldMap (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) :
    (V.restrictField K).toBasedCategory ⥤ᵇ (W.restrictField K).toBasedCategory :=
  toRestrictField (forgetScalars V ⋙ F.toFunctor)
    ((congrArg (forgetScalars V ⋙ ·) F.w).trans (forgetScalars_comp V))

/-- The restriction of a 2-morphism. -/
def restrictFieldHom {F G : V.toBasedCategory ⥤ᵇ W.toBasedCategory} (t : F ⟶ G) :
    restrictFieldMap K F ⟶ restrictFieldMap K G :=
  homToRestrictField (Functor.whiskerLeft (forgetScalars V) t.toNatTrans)
    fun _ => exists_map_eq_eqToHom _ (t.isHomLift' _)

theorem restrictFieldMap_id :
    restrictFieldMap K (BasedFunctor.id V.toBasedCategory) = BasedFunctor.id _ :=
  eq_of_comp_forgetScalars rfl

theorem restrictFieldMap_comp {Z : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    restrictFieldMap K (F.comp G) = (restrictFieldMap K F).comp (restrictFieldMap K G) :=
  eq_of_comp_forgetScalars rfl

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement.StackLine

open DerivedGeometry ClassicalPrestack

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  {V W : ClassicalPrestack k} {M N : StackLine V}

/-- The restriction of an isomorphism of lines. -/
def Iso.restrictField (e : M.Iso N) : (M.restrictField K).Iso (N.restrictField K) where
  app (P : ScalarPoint K V) := e.app P.point
  naturality {P Q : ScalarPoint K V} (φ : P ⟶ Q) := e.naturality φ.hom

theorem restrictField_trivial : (trivial V).restrictField K = trivial (V.restrictField K) :=
  rfl

theorem restrictField_tensor :
    (M.tensor N).restrictField K = (M.restrictField K).tensor (N.restrictField K) :=
  rfl

/-- The restriction of an inverse image. -/
def restrictFieldPullback (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) (M : StackLine W) :
    ((M.pullback F).restrictField K).Iso ((M.restrictField K).pullback (restrictFieldMap K F)) where
  app (P : ScalarPoint K V) :=
    { toFun x := x
      invFun x := x
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' (r : V.p.obj P.point) (x : M.module (F.obj P.point)) :=
        congrArg (fun s : W.p.obj (F.obj P.point) => s • x) (eqToHom_ofScalars_apply
          ((restrictFieldMap K F).w_obj P).symm (F.w_obj P.point).symm r).symm }
  naturality _ _ := rfl

end LanglandsStatement.StackLine

end
