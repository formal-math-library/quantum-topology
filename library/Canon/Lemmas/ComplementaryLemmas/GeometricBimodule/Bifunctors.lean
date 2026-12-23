import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.ProjectiveTensor

/-!
# The tensor product bifunctors

The tensor products of geometric bimodules with geometric bimodules, with modules and with
projective modules are bifunctors, as `Khovanov.GeometricBimodule.TensorBifunctors` asks.
-/

open CategoryTheory Khovanov

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {k m n : ℕ}

/-- The tensor product of geometric bimodules, as a bifunctor. -/
def geometricFunctor (k m n : ℕ) :
    Khovanov.GeometricBimodule k m ⥤ Khovanov.GeometricBimodule m n ⥤
      Khovanov.GeometricBimodule k n where
  obj M :=
    { obj := fun N => ⟨tensor M.obj N.obj, isGeometric_tensor M.property N.property⟩
      map := fun g => ObjectProperty.homMk (tensorMap (𝟙 M.obj) g.hom)
      map_id := fun _ => ObjectProperty.hom_ext _ tensorMap_id
      map_comp := fun _ _ => ObjectProperty.hom_ext _ (tensor_hom_ext fun _ _ => rfl) }
  map f :=
    { app := fun N => ObjectProperty.homMk (tensorMap f.hom (𝟙 N.obj))
      naturality := fun _ _ _ => ObjectProperty.hom_ext _ (tensor_hom_ext fun _ _ => rfl) }
  map_id _ := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ tensorMap_id)
  map_comp _ _ := NatTrans.ext (funext fun _ =>
    ObjectProperty.hom_ext _ (tensor_hom_ext fun _ _ => rfl))

/-- The tensor product of geometric bimodules and projective modules, as a bifunctor. -/
def projectiveFunctor (m n : ℕ) :
    Khovanov.GeometricBimodule m n ⥤ ProjArcModule n ⥤ ProjArcModule m where
  obj M := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (moduleFunctor m n).obj M)
    fun P => projective_moduleFunctor M P.property
  map f :=
    { app := fun P => ObjectProperty.homMk (((moduleFunctor m n).map f).app P.obj)
      naturality := fun _ _ g => ObjectProperty.hom_ext _
        (((moduleFunctor m n).map f).naturality g.hom) }
  map_id M := NatTrans.ext (funext fun P => ObjectProperty.hom_ext _
    (congrArg (fun α => α.app P.obj) ((moduleFunctor m n).map_id M)))
  map_comp f g := NatTrans.ext (funext fun P => ObjectProperty.hom_ext _
    (congrArg (fun α => α.app P.obj) ((moduleFunctor m n).map_comp f g)))

/-- **The tensor product bifunctors** of Khovanov. -/
def tensorBifunctors : Khovanov.GeometricBimodule.TensorBifunctors where
  bimodule := geometricFunctor _ _ _
  bimoduleEquiv _ _ := LinearEquiv.refl ℤ _
  isTensor _ _ := ⟨fun _ _ _ _ => tmul_mem, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  map_tmul _ _ _ _ := rfl
  module := moduleFunctor _ _
  moduleEquiv _ _ := LinearEquiv.refl ℤ _
  isTensorModule M N := ⟨fun _ _ _ _ => tmul_mem (M := M.obj) (N := ofModule N), fun _ _ _ => rfl⟩
  map_tmul_module _ _ _ _ := rfl
  proj := projectiveFunctor _ _
  projIso := NatIso.ofComponents (fun M => NatIso.ofComponents (fun P => Iso.refl _) fun _ => by
    exact (Category.comp_id _).trans (Category.id_comp _).symm) fun _ => by
      exact NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end ComplementaryLemmas.GeometricBimodule
