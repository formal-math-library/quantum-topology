import Canon.Algebra.Category.CommAlgCat.RestrictScalars
import Canon.LanglandsStatement.StackLine

/-!
# Restriction of prestacks in groupoids to the algebras over an algebra

Let `K` be an algebra over `k`.  A prestack in groupoids on `k`-algebras has a base change to `K`, a
prestack in groupoids on `K`-algebras with the same points: a point of it is a point over a
`k`-algebra together with a map from `K` to this algebra.  Lines on the prestack restrict to it.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.restrictField K V`: the restriction to `K`-algebras.
* `LanglandsStatement.StackLine.restrictField K M`: the restriction of a line.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  (V : ClassicalPrestack k)

/-- An algebra with scalars in `K`, as an algebra over `K`. -/
abbrev ofScalars {K : Type u} [CommRing K] [Algebra k K] {A : CommAlgCat.{u} k} (s : K →ₐ[k] A) :
    CommAlgCat.{u} K :=
  letI := s.toRingHom.toAlgebra
  CommAlgCat.of K A

/-- A point of a prestack on `k`-algebras over an algebra with scalars in `K`. -/
structure ScalarPoint where
  /-- The point. -/
  point : V.obj
  /-- The scalars in its algebra. -/
  scalars : K →ₐ[k] V.p.obj point

namespace ScalarPoint

variable {K V}

/-- A morphism of points that respects the scalars. -/
@[ext]
structure Hom (P Q : ScalarPoint K V) where
  /-- The morphism of points. -/
  hom : P.point ⟶ Q.point
  w : (V.p.map hom).hom.comp P.scalars = Q.scalars

instance category : Category.{u} (ScalarPoint K V) where
  Hom := Hom
  id P := { hom := 𝟙 _, w := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      w := by rw [V.p.map_comp, CommAlgCat.hom_comp, AlgHom.comp_assoc, f.w, g.w] }
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

end ScalarPoint

/-- The algebras over `K` of the points. -/
def scalarAlgebra : ScalarPoint K V ⥤ CommAlgCat.{u} K where
  obj P := ofScalars P.scalars
  map {P Q} f :=
    letI := P.scalars.toRingHom.toAlgebra
    letI := Q.scalars.toRingHom.toAlgebra
    CommAlgCat.ofHom { (V.p.map f.hom).hom.toRingHom with
      commutes' := fun x => DFunLike.congr_fun f.w x }
  map_id P := by
    ext x
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (V.p.map_id P.point)) x
  map_comp f g := by
    ext x
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (V.p.map_comp f.hom g.hom)) x

variable {K V}

/-- Equal scalars on one ring give equal algebras, by the identity. -/
private theorem eqToHom_of_apply {A : Type u} [CommRing A] {α β : Algebra K A} (h : α = β) (x : A) :
    (eqToHom (congrArg (fun a => @CommAlgCat.of K _ A _ a) h)).hom x = x := by
  subst h
  rfl

/-- A map of `k`-algebras to an algebra over `K` is one of algebras with scalars in `K`. -/
private theorem exists_ofHom_comp_eqToHom {A B : CommAlgCat.{u} k} (s : K →ₐ[k] A) (g : A ⟶ B)
    {S : CommAlgCat.{u} K} (f : ofScalars s ⟶ S)
    (e : B = (CommAlgCat.restrictScalarsAlgebraMap k K).obj S)
    (h : ∀ x, (g ≫ eqToHom e).hom x = f.hom x) :
    ∃ e' : ofScalars (g.hom.comp s) = S,
      (letI := s.toRingHom.toAlgebra
       letI := (g.hom.comp s).toRingHom.toAlgebra
       (CommAlgCat.ofHom { g.hom.toRingHom with commutes' := fun _ => rfl } :
        ofScalars s ⟶ ofScalars (g.hom.comp s))) ≫ eqToHom e' = f := by
  subst e
  have hα : (g.hom.comp s).toRingHom.toAlgebra = S.algebra := by
    refine Algebra.algebra_ext _ _ fun x => ?_
    have := h (s x)
    simp only [eqToHom_refl, Category.comp_id] at this
    refine this.trans ?_
    let := s.toRingHom.toAlgebra
    exact f.hom.commutes x
  refine ⟨congrArg (fun a => @CommAlgCat.of K _ S _ a) hα, ?_⟩
  ext x
  refine (eqToHom_of_apply hα (g.hom x)).trans ?_
  simpa using h x

namespace ScalarPoint

/-- A map of `K`-algebras out of the algebra of a point, as a map of `k`-algebras. -/
def restrictHom (P : ScalarPoint K V) {S : CommAlgCat.{u} K} (f : ofScalars P.scalars ⟶ S) :
    V.p.obj P.point ⟶ (CommAlgCat.restrictScalarsAlgebraMap k K).obj S :=
  letI : Algebra k S := Algebra.compHom S (algebraMap k K)
  CommAlgCat.ofHom { f.hom.toRingHom with
    commutes' := fun r => (congrArg f.hom (P.scalars.commutes r)).symm.trans (by
      let := P.scalars.toRingHom.toAlgebra
      exact f.hom.commutes (algebraMap k K r)) }

theorem exists_isHomLift (P : ScalarPoint K V) {S : CommAlgCat.{u} K}
    (f : (scalarAlgebra K V).obj P ⟶ S) :
    ∃ (Q : ScalarPoint K V) (φ : P ⟶ Q), (scalarAlgebra K V).IsHomLift f φ := by
  obtain ⟨b, φ, hφ⟩ := V.exists_lift P.point (P.restrictHom f)
  have e : V.p.obj b = (CommAlgCat.restrictScalarsAlgebraMap k K).obj S :=
    IsHomLift.codomain_eq V.p (P.restrictHom f) φ
  have h : V.p.map φ ≫ eqToHom e = P.restrictHom f := by
    rw [IsHomLift.fac' V.p (P.restrictHom f) φ]
    simp
  let Q : ScalarPoint K V := ⟨b, (V.p.map φ).hom.comp P.scalars⟩
  let m : P ⟶ Q := ⟨φ, rfl⟩
  obtain ⟨e', he⟩ : ∃ e' : (scalarAlgebra K V).obj Q = S,
      (scalarAlgebra K V).map m ≫ eqToHom e' = f :=
    exists_ofHom_comp_eqToHom P.scalars (V.p.map φ) f e
      fun x => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x
  exact ⟨Q, m, IsHomLift.of_fac' (scalarAlgebra K V) f m rfl e' (by simp [← he])⟩

theorem existsUnique_hom {P Q T : ScalarPoint K V} (φ : P ⟶ Q)
    (g : (scalarAlgebra K V).obj Q ⟶ (scalarAlgebra K V).obj T) (φ' : P ⟶ T)
    (h : (scalarAlgebra K V).map φ' = (scalarAlgebra K V).map φ ≫ g) :
    ∃! χ : Q ⟶ T, (scalarAlgebra K V).map χ = g ∧ φ ≫ χ = φ' := by
  have hg (x : K) : g.hom (Q.scalars x) = T.scalars x := by
    let := Q.scalars.toRingHom.toAlgebra
    let := T.scalars.toRingHom.toAlgebra
    exact g.hom.commutes x
  let g' : V.p.obj Q.point ⟶ V.p.obj T.point := CommAlgCat.ofHom { g.hom.toRingHom with
    commutes' := fun r => by
      have h₁ := hg (algebraMap k K r)
      rw [Q.scalars.commutes, T.scalars.commutes] at h₁
      exact h₁ }
  have h' : V.p.map φ'.hom = V.p.map φ.hom ≫ g' := by
    ext x
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x
  have : V.p.IsHomLift (V.p.map φ.hom ≫ g') φ'.hom := h' ▸ IsHomLift.map V.p φ'.hom
  have := V.isStronglyCocartesian φ.hom
  obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := Functor.IsStronglyCocartesian.universal_property V.p
    (V.p.map φ.hom) φ.hom g' _ rfl φ'.hom
  have hχ' : V.p.map χ = g' := (IsHomLift.eq_of_isHomLift V.p g' χ).symm
  refine ⟨⟨χ, ?_⟩, ⟨?_, Hom.ext hc⟩, fun χ' ⟨hχ', hc'⟩ => Hom.ext (hu χ'.hom ⟨?_, ?_⟩)⟩
  · rw [hχ']
    ext x
    exact hg x
  · ext x
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hχ') x
  · have : V.p.map χ'.hom = g' := by
      ext x
      exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hχ') x
    exact this ▸ IsHomLift.map V.p χ'.hom
  · exact congrArg Hom.hom hc'

end ScalarPoint

variable (K V) in
/-- The restriction of a prestack in groupoids on `k`-algebras to the algebras over an algebra `K`,
its base change to `K`. -/
def restrictField : ClassicalPrestack K where
  toBasedCategory := BasedCategory.ofFunctor (scalarAlgebra K V)
  exists_lift P _ f := ScalarPoint.exists_isHomLift P f
  isStronglyCocartesian φ := isStronglyCocartesian_of_unique _ φ fun g φ' h =>
    ScalarPoint.existsUnique_hom φ g φ' h

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement.StackLine

open DerivedGeometry ClassicalPrestack

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  {V : ClassicalPrestack k}

/-- The restriction of a line to the points over algebras over `K`. -/
def restrictField (M : StackLine V) : StackLine (V.restrictField K) where
  module (P : ScalarPoint K V) := (M.module P.point : ModuleCat (V.p.obj P.point))
  invertible (P : ScalarPoint K V) := M.invertible P.point
  map {P Q : ScalarPoint K V} (φ : P ⟶ Q) := M.map φ.hom
  map_smul {P Q : ScalarPoint K V} (φ : P ⟶ Q) := M.map_smul φ.hom
  span_range_map {P Q : ScalarPoint K V} (φ : P ⟶ Q) := M.span_range_map φ.hom
  map_id (P : ScalarPoint K V) := M.map_id P.point
  map_comp {P Q R : ScalarPoint K V} (φ : P ⟶ Q) (ψ : Q ⟶ R) := M.map_comp φ.hom ψ.hom

end LanglandsStatement.StackLine

end
