import Canon.AlgebraicGeometry.LogScheme.Basic
import Mathlib.Algebra.Category.MonCat.FilteredColimits

/-!
# Germs of a log structure

The monoid of germs at a point of the sections of a log structure, with its map to the local ring.
Sections are determined by their germs, and compatible germs glue.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace ComplementaryLemmas.LogStructure

variable {X : Scheme.{u}} (L : X.LogStructure) (x : X)

/-- The monoid of germs at `x` of the sections of a log structure. -/
noncomputable def germs : CommMonCat.{u} :=
  CommMonCat.FilteredColimits.colimit ((OpenNhds.inclusion x).op ⋙ L.monoid)

variable {x}

/-- The germ at `x` of a section of a log structure. -/
noncomputable def germ {U : X.Opens} (hx : x ∈ U) : L.monoid.obj (op U) →* germs L x :=
  ((CommMonCat.FilteredColimits.colimitCocone
    ((OpenNhds.inclusion x).op ⋙ L.monoid)).ι.app (op ⟨U, hx⟩)).hom

/-- Restricting a section does not change its germ. -/
lemma germ_res {U V : X.Opens} (i : V ⟶ U) (hx : x ∈ V) (m : L.monoid.obj (op U)) :
    germ L hx (L.monoid.map i.op m) = germ L (i.le hx) m :=
  ConcreteCategory.congr_hom ((CommMonCat.FilteredColimits.colimitCocone
    ((OpenNhds.inclusion x).op ⋙ L.monoid)).w
      (show op (⟨U, i.le hx⟩ : OpenNhds x) ⟶ op ⟨V, hx⟩ from (homOfLE i.le).op)) m

/-- Every germ is the germ of a section. -/
lemma exists_germ_eq (p : germs L x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (m : L.monoid.obj (op U)), germ L hx m = p := by
  obtain ⟨j, y, rfl⟩ := Concrete.isColimit_exists_rep _
    (CommMonCat.FilteredColimits.colimitCoconeIsColimit
      ((OpenNhds.inclusion x).op ⋙ L.monoid)) p
  exact ⟨j.unop.1, j.unop.2, y, rfl⟩

/-- Sections with the same germ at a point agree near it. -/
lemma exists_res_eq {U V : X.Opens} (hU : x ∈ U) (hV : x ∈ V) {m : L.monoid.obj (op U)}
    {n : L.monoid.obj (op V)} (h : germ L hU m = germ L hV n) :
    ∃ (W : X.Opens) (_ : x ∈ W) (i : W ⟶ U) (j : W ⟶ V),
      L.monoid.map i.op m = L.monoid.map j.op n := by
  let F := (OpenNhds.inclusion x).op ⋙ L.monoid
  have : PreservesColimit F (forget CommMonCat.{u}) := inferInstance
  obtain ⟨k, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq F
    (i := op ⟨U, hU⟩) (j := op ⟨V, hV⟩)
    (CommMonCat.FilteredColimits.colimitCoconeIsColimit F) m n h
  exact ⟨k.unop.1, k.unop.2, homOfLE f.unop.le, homOfLE g.unop.le, hfg⟩

/-- The structure map of a log structure is compatible with restriction. -/
lemma α_res {U V : X.Opens} (i : V ⟶ U) (m : L.monoid.obj (op U)) :
    (L.α.app (op V)).hom (L.monoid.map i.op m) =
      X.presheaf.map i.op ((L.α.app (op U)).hom m : Γ(X, U)) :=
  ConcreteCategory.congr_hom (L.α.naturality i.op) m

/-- The map on germs given by a compatible family of maps on sections. -/
noncomputable def germsDesc (c : Cocone ((OpenNhds.inclusion x).op ⋙ L.monoid)) :
    germs L x →* c.pt :=
  ((CommMonCat.FilteredColimits.colimitCoconeIsColimit
    ((OpenNhds.inclusion x).op ⋙ L.monoid)).desc c).hom

/-- The map `germsDesc` on the germ of a section. -/
lemma germsDesc_germ (c : Cocone ((OpenNhds.inclusion x).op ⋙ L.monoid)) {U : X.Opens}
    (hx : x ∈ U) (m : L.monoid.obj (op U)) :
    germsDesc L c (germ L hx m) = c.ι.app (op ⟨U, hx⟩) m :=
  ConcreteCategory.congr_hom ((CommMonCat.FilteredColimits.colimitCoconeIsColimit
    ((OpenNhds.inclusion x).op ⋙ L.monoid)).fac c (op ⟨U, hx⟩)) m

/-- The structure map of a log structure on germs. -/
noncomputable def germsHom (x : X) : germs L x →* X.presheaf.stalk x :=
  germsDesc L
    { pt := .of (X.presheaf.stalk x)
      ι :=
        { app U := CommMonCat.ofHom ((X.presheaf.germ U.unop.1 x U.unop.2).hom.toMonoidHom.comp
            (L.α.app (op U.unop.1)).hom)
          naturality _ V i := CommMonCat.hom_ext <| MonoidHom.ext fun m ↦
            (congrArg (X.presheaf.germ V.unop.1 x V.unop.2)
              (α_res L ((OpenNhds.inclusion x).map i.unop) m)).trans
                (X.presheaf.germ_res_apply _ x V.unop.2 _) } }

/-- The structure map on the germ of a section. -/
lemma germsHom_germ {U : X.Opens} (hx : x ∈ U) (m : L.monoid.obj (op U)) :
    germsHom L x (germ L hx m) = X.presheaf.germ U x hx (L.α.app (op U) m) :=
  germsDesc_germ ..

/-- Two sections of a log structure with the same germs are equal. -/
lemma eq_of_germ_eq {U : X.Opens} {m n : L.monoid.obj (op U)}
    (h : ∀ (x : X) (hx : x ∈ U), germ L hx m = germ L hx n) : m = n := by
  choose W hW i j hij using fun x : U ↦ exists_res_eq L x.2 x.2 (h x.1 x.2)
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨L.monoid, L.isSheaf⟩ W U i
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hW ⟨x, hx⟩⟩) m n fun x ↦ (hij x).trans
      (congrArg (fun k : W x ⟶ U ↦ L.monoid.map k.op n) (Subsingleton.elim _ _))

/-- Germs at all points which are locally the germs of a section are the germs of a section. -/
lemma exists_germ_eq_of_locally (p : ∀ x : X, germs L x)
    (hp : ∀ x, ∃ (W : X.Opens) (_ : x ∈ W) (m : L.monoid.obj (op W)),
      ∀ (y : X) (hy : y ∈ W), germ L hy m = p y) :
    ∃ m : L.monoid.obj (op ⊤), ∀ x, germ L (Opens.mem_top x) m = p x := by
  choose W hW m hm using hp
  obtain ⟨n, hn, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨L.monoid, L.isSheaf⟩ W ⊤
    (fun x ↦ homOfLE le_top) (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hW x⟩) m fun x y ↦
      eq_of_germ_eq L fun z hz ↦ (germ_res L _ hz _).trans ((hm x z hz.1).trans
        ((hm y z hz.2).symm.trans (germ_res L _ hz _).symm))
  refine ⟨n, fun x ↦ ?_⟩
  rw [← hm x x (hW x), ← hn x]
  exact (germ_res L _ (hW x) n).symm

/-- A section over an invertible function is determined by the function. -/
lemma eq_of_α_eq {U : X.Opensᵒᵖ} {m n : L.monoid.obj U} (hm : IsUnit ((L.α.app U).hom m))
    (h : (L.α.app U).hom m = (L.α.app U).hom n) : m = n :=
  (L.isLogStructure U).injOn hm (show IsUnit ((L.α.app U).hom n) from h ▸ hm) h

/-- A section over an invertible function is invertible. -/
lemma isUnit_of_isUnit_α {U : X.Opensᵒᵖ} (m : L.monoid.obj U) (hm : IsUnit (L.α.app U m)) :
    IsUnit m := by
  obtain ⟨m', hm', h⟩ := (L.isLogStructure U).surjOn (show IsUnit (↑hm.unit⁻¹ : _) from
    Units.isUnit _)
  refine IsUnit.of_mul_eq_one m' (eq_of_α_eq L ?_ ?_)
  · rw [map_mul]
    exact hm.mul hm'
  · rw [map_mul, map_one, h]
    exact hm.mul_val_inv

/-- The invertible sections of a log structure are the invertible functions. -/
noncomputable def unitsEquiv (U : X.Opens) : (L.monoid.obj (op U))ˣ ≃* Γ(X, U)ˣ :=
  MulEquiv.ofBijective (Units.map (N := Γ(X, U)) (L.α.app (op U)).hom)
    ⟨fun m n h ↦ Units.ext (eq_of_α_eq L (IsUnit.map _ m.isUnit) (congrArg Units.val h)), fun w ↦ by
      obtain ⟨m, hm, h⟩ := (L.isLogStructure (op U)).surjOn w.isUnit
      exact ⟨(isUnit_of_isUnit_α L m hm).unit, Units.ext h⟩⟩

/-- The structure map at the section of an invertible function. -/
lemma α_unitsEquiv_symm {U : X.Opens} (w : Γ(X, U)ˣ) :
    (L.α.app (op U)).hom ((unitsEquiv L U).symm w : L.monoid.obj (op U)) = (w : Γ(X, U)) :=
  congrArg Units.val ((unitsEquiv L U).apply_symm_apply w)

/-- A germ over a unit of the local ring is invertible. -/
lemma isUnit_of_isUnit_germsHom (p : germs L x) (hp : IsUnit (germsHom L x p)) : IsUnit p := by
  obtain ⟨U, hx, m, rfl⟩ := exists_germ_eq L p
  rw [germsHom_germ] at hp
  obtain ⟨V, i, hV, h⟩ := X.toRingedSpace.isUnit_res_of_isUnit_germ U _ x hx hp
  rw [← germ_res L i hV]
  exact IsUnit.map _ (isUnit_of_isUnit_α L _ (Eq.subst (motive := fun a : Γ(X, V) ↦ IsUnit a)
    (ConcreteCategory.congr_hom (L.α.naturality i.op) m).symm h))

/-- Every unit of the local ring is the image of a germ. -/
lemma exists_germsHom_eq (a : X.presheaf.stalk x) (ha : IsUnit a) : ∃ p, germsHom L x p = a := by
  obtain ⟨U, hx, s, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨V, i, hV, h⟩ := X.toRingedSpace.isUnit_res_of_isUnit_germ U _ x hx ha
  obtain ⟨m, -, hm⟩ := (L.isLogStructure (op V)).surjOn h
  refine ⟨germ L hV m, ?_⟩
  rw [germsHom_germ]
  refine (congrArg _ hm).trans ?_
  exact X.presheaf.germ_res_apply _ x hV s

/-- Only the germ `1` lies over `1`. -/
lemma eq_one_of_germsHom_eq_one (p : germs L x) (hp : germsHom L x p = 1) : p = 1 := by
  obtain ⟨U, hx, m, rfl⟩ := exists_germ_eq L p
  rw [germsHom_germ, ← map_one (X.presheaf.germ U x hx).hom] at hp
  obtain ⟨V, hV, i, j, h⟩ := X.presheaf.germ_eq x hx hx _ _ hp
  have h' : (L.α.app (op V)).hom (L.monoid.map i.op m) = 1 :=
    (α_res L i m).trans (h.trans (map_one _))
  have h1 : L.monoid.map i.op m = 1 :=
    eq_of_α_eq L (by rw [h']; exact isUnit_one) (by rw [h', map_one])
  rw [← germ_res L i hV, h1, map_one]

/-- The monoid of germs has the same units as the local ring. -/
lemma bijOn_germsHom :
    Set.BijOn (germsHom L x) {p | IsUnit (germsHom L x p)} {a | IsUnit a} := by
  refine ⟨fun _ hp ↦ hp, fun p hp q hq hpq ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := isUnit_of_isUnit_germsHom L p hp
    obtain ⟨q, rfl⟩ := isUnit_of_isUnit_germsHom L q hq
    refine Units.ext_iff.mp (mul_inv_eq_one.mp (Units.ext (eq_one_of_germsHom_eq_one L _ ?_)))
    rw [Units.val_mul, map_mul, hpq, ← map_mul, Units.mul_inv, map_one]
  · obtain ⟨p, rfl⟩ := exists_germsHom_eq L a ha
    exact ⟨p, ha, rfl⟩

end ComplementaryLemmas.LogStructure
