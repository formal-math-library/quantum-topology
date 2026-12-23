import Canon.Lemmas.DerivedGeometry.Covectors.Pullback

/-!
# Covectors along isomorphisms

## Main result

* `DerivedGeometry.ClassicalPrestack.Covector.exists_isExtension_of_iso`: a covector is an extension
  along each isomorphism.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack.Covector

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {x y : X.obj}

/-- **Covectors restrict along isomorphisms.** -/
theorem exists_isExtension_of_iso (i : x ≅ y) (ζ : Covector y) :
    ∃ ξ : Covector x, ξ.IsExtension i.hom ζ := by
  let m := i.hom
  let e := (X.p.map i.inv).hom
  have he (a) : e ((X.p.map m).hom a) = a :=
    congrArg (fun f => f.hom a) (X.p.mapIso i).hom_inv_id
  have he' (a) : (X.p.map m).hom (e a) = a :=
    congrArg (fun f => f.hom a) (X.p.mapIso i).inv_hom_id
  let F {w} (g : w ⟶ x) (D : tangentVectors (X.p.map g).hom) :
      tangentVectors (X.p.map (g ≫ m)).hom :=
    ⟨(X.p.map m).hom.toLinearMap ∘ₗ D.1, fun a b => by simp [D.2 a b]⟩
  refine ⟨{ toFun := fun w g =>
              { toFun := fun D => e (ζ.toFun (g ≫ m) (F g D))
                map_add' := fun D D' => ?_
                map_smul' := fun c D => ?_ }
            map_comp := fun w w' n g D => congrArg e ?_ }, fun w g D E hE => ?_⟩
  · rw [← map_add, ← map_add]
    refine congrArg (fun D => e (ζ.toFun (g ≫ m) D)) (Subtype.ext (LinearMap.ext fun a => ?_))
    simp [F]
  · have h : F g (c • D) = (X.p.map m).hom c • F g D :=
      Subtype.ext (LinearMap.ext fun a => by simp [F])
    rw [h, map_smul, smul_eq_mul, map_mul, he]
    rfl
  · exact (toFun_congr ζ (Category.assoc n g m) rfl).trans (ζ.map_comp n (g ≫ m) (F g D))
  · exact (congrArg (ζ.toFun (g ≫ m)) (Subtype.ext (LinearMap.ext hE))).trans (he' _).symm

/-- A covector that is the differential of a function along an isomorphism is the differential of
this function. -/
theorem IsExtension.toFun_eq_of_iso {i : x ≅ y} {ξ : Covector x} {ζ : Covector y}
    (h : ξ.IsExtension i.hom ζ) {w : X.obj} {g : w ⟶ x} {a : X.p.obj w}
    (ha : ∀ D : tangentVectors (X.p.map (g ≫ i.hom)).hom, ζ.toFun (g ≫ i.hom) D = D.1 a)
    (D : tangentVectors (X.p.map g).hom) : ξ.toFun g D = D.1 a :=
  (CommAlgCat.algEquivOfIso (X.p.mapIso i)).injective
    ((h g D ⟨(X.p.map i.hom).hom.toLinearMap ∘ₗ D.1, fun a b => by simp [D.2 a b]⟩
      fun _ => rfl).symm.trans (ha _))

end DerivedGeometry.ClassicalPrestack.Covector

end
