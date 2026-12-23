/-
Formal complexes of embedded and of abstract cobordisms within `Kob`.
-/
import Canon.Lemmas.BarNatan.DiskCob3l.BracketForget
import Canon.Lemmas.CategoryTheory.FreeFunctor

/-!
# Regarding a formal complex within `Kob` when the embedding is forgotten

A formal complex of cobordisms that are embedded in the cylinder is regarded within `Kob` by
`BarNatan.toDiskKob`, a formal complex of abstract cobordisms by `BarNatan.toKob`: the entries of
the differentials are taken modulo the local relations.

## Main result

* `BarNatan.nonempty_toDiskKob_comp_forget_iso`: forgetting the embedding carries the first functor
  to the second.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

namespace DiskCob3l

/-- The functor that takes a formal combination of embedded cobordisms to its class modulo the local
relations. -/
def quotient (k : ℕ) : Free ℤ (DiskCob3 (circlePoints k)) ⥤ DiskCob3l (circlePoints k) :=
  CategoryTheory.Quotient.functor _

instance (k : ℕ) : (quotient k).Additive :=
  inferInstanceAs (CategoryTheory.Quotient.functor _).Additive

/-- The class of a formal combination of embedded cobordisms becomes the class of the combination of
the underlying abstract cobordisms. -/
theorem forget_map_quotient_map {k : ℕ} {S S' : DiskCob3 (circlePoints k)}
    (x : DiskCob3.freeOf S ⟶ DiskCob3.freeOf S') : (forget k).map ((quotient k).map x) =
      (Cob3l.quotient k).map ((Free.mapFunctor ℤ (DiskCob3.forget k)).map x) := by
  let F := quotient k ⋙ forget k
  let G := Free.mapFunctor ℤ (DiskCob3.forget k) ⋙ Cob3l.quotient k
  have : F.Additive := Functor.instAdditiveComp _ _
  have : G.Additive := Functor.instAdditiveComp _ _
  change F.map x = G.map x
  have hx := DiskCob3.mem_closure_freeMk x
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨C, hC, rfl⟩ := hx
    exact (forget_map_homMk hC).trans (congrArg (Cob3l.quotient k).map
      (Free.mapFunctor_map_embedding ℤ (DiskCob3.forget k) (DiskCob3.homMk C hC))).symm
  | zero => exact (F.map_zero _ _).trans (G.map_zero _ _).symm
  | add x y _ _ hx hy => exact F.map_add.trans ((congrArg₂ (· + ·) hx hy).trans G.map_add.symm)
  | neg x _ hx => exact F.map_neg.trans ((congrArg (- ·) hx).trans G.map_neg.symm)

end DiskCob3l

open DiskCob3l

/-- **Regarding a formal complex within `Kob`** is the same with embedded and with abstract
cobordisms: when the embedding of the cobordisms is forgotten, the functor `BarNatan.toDiskKob`
becomes `BarNatan.toKob`. -/
theorem nonempty_toDiskKob_comp_forget_iso (k : ℕ) :
    Nonempty (toDiskKob k ⋙ mapKom (forget k).mapMat_ ≅
      mapKom (Free.mapFunctor ℤ (DiskCob3.forget k)).mapMat_ ⋙ toKob k) := by
  let F := (quotient k).mapMat_ ⋙ (forget k).mapMat_
  let G := (Free.mapFunctor ℤ (DiskCob3.forget k)).mapMat_ ⋙ (Cob3l.quotient k).mapMat_
  have : F.Additive := Functor.instAdditiveComp _ _
  have : G.Additive := Functor.instAdditiveComp _ _
  let α : F ≅ G := NatIso.ofComponents (fun M => Iso.refl _) fun {M N} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    ext i j
    exact forget_map_quotient_map (f i j)
  exact ⟨NatIso.ofComponents
    (fun K => ObjectProperty.isoMk _ ((NatIso.mapHomologicalComplex α _).app K.obj)) fun {K L} f =>
      ObjectProperty.hom_ext _ ((NatIso.mapHomologicalComplex α _).hom.naturality f.hom)⟩

end BarNatan
