/-
Tests for exact triangles of p-DG modules.
-/
import Canon.Algebra.PDG.Triangle
import Canon.Lemmas.FurtherTheory.PDGTriangle.Cohomology
import Canon.Lemmas.FurtherTheory.PDGTriangle.Maps
import Canon.Lemmas.FurtherTheory.PDGTriangle.TwoStep
import Canon.Lemmas.PDG.Derived.ConeHomotopy
import Canon.Lemmas.PDG.Derived.GroundField
import Canon.Lemmas.PDG.Derived.ShortExact
import Canon.Lemmas.PDG.FieldTwo
import Canon.Lemmas.PDG.Fixture

/-!
# Tests for exact triangles

Standard triangles are exact, as are those of split short exact sequences and of identities, so
the cone differential makes the cone of an identity zero.  Exactness depends only on the
isomorphism class of the sextuple, two
consecutive maps compose to zero, and the same objects with one map replaced by zero need not form
an exact triangle.  Over a field every short exact sequence gives an exact triangle, also one that
is not split over the algebra, and an acyclic module that is not contractible gives an exact
triangle with two zero vertices, so exactness is that of the derived category and not of the
homotopy category.  Over a field the quasi-isomorphisms inverted there are the morphisms that are
bijective on slash, or on backslash, cohomology, and they need not be invertible up to homotopy.
Every morphism begins an exact triangle, squares give morphisms of triangles, and a rotated
triangle is exact with a negative sign.  For `p = 3` the sequence `V₀ → V₁ → V₀` gives a triangle
that fixes the sign of the connecting map.
-/

noncomputable section

open CategoryTheory

namespace PDG

namespace TriangleSanity

universe u

open FieldTwo

section General

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {M N : Mod A}

/-- Property. A standard triangle is exact. -/
theorem isExactTriangle_standard (u : M ⟶ N) :
    IsExactTriple (toDerivedMap u) (toDerivedMap (Mod.coneIncl u))
      (toDerivedMap (Mod.coneProj u) ≫ (DerivedCategory.suspensionIso M).inv) :=
  ⟨M, N, u, Iso.refl _, Iso.refl _, Iso.refl _, by simp, by simp, by simp⟩

/-- Property. In a standard triangle the second map followed by the third is zero. -/
theorem coneIncl_comp_coneProj (u : M ⟶ N) : Mod.coneIncl u ≫ Mod.coneProj u = 0 :=
  Mod.hom_ext fun _ => Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl

/-- Property. A sextuple isomorphic to an exact triangle is exact. -/
theorem isExactTriangle_of_iso {X Y Z X' Y' Z' : DerivedCategory A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ (DerivedCategory.suspension A).obj X} (e₁ : X' ≅ X) (e₂ : Y' ≅ Y) (e₃ : Z' ≅ Z)
    (ht : IsExactTriple f g h) :
    IsExactTriple (e₁.hom ≫ f ≫ e₂.inv) (e₂.hom ≫ g ≫ e₃.inv)
      (e₃.hom ≫ h ≫ (DerivedCategory.suspension A).map e₁.inv) := by
  obtain ⟨M, N, u, a, b, c, hf, hg, hh⟩ := ht
  refine ⟨M, N, u, e₁ ≪≫ a, e₂ ≪≫ b, e₃ ≪≫ c, ?_, ?_, ?_⟩
  · simp [hf]
  · simp [hg]
  · rw [Iso.trans_hom e₁ a, Iso.trans_hom e₃ c, Category.assoc, Category.assoc, Category.assoc,
      ← (DerivedCategory.suspension A).map_comp_assoc, Iso.inv_hom_id_assoc, hh]

/-- Property. In an exact triangle the first map followed by the second is zero. -/
theorem comp_eq_zero {X Y Z : DerivedCategory A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ (DerivedCategory.suspension A).obj X} (ht : IsExactTriple f g h) :
    ∃ (M W : Mod A) (a : X ≅ toDerived M) (c : Z ≅ toDerived W),
      a.inv ≫ f ≫ g ≫ c.hom = toDerivedMap (0 : M ⟶ W) := by
  obtain ⟨M, _, u, a, b, c, hf, hg, -⟩ := ht
  refine ⟨M, Mod.cone u, a, c, ?_⟩
  rw [hg, ← Category.assoc f, hf, Category.assoc, Iso.inv_hom_id_assoc]
  refine ((derivedQ A).map_comp _ _).symm.trans (congrArg (derivedQ A).map ?_)
  rw [← Functor.map_comp, functor_map_eq_iff]
  exact (Mod.isNullHomotopic_comp_coneIncl u).congr fun m => by simp

/-- The inclusion into the cone of a null-homotopic morphism has a retraction. -/
theorem exists_retraction (u : M ⟶ N)
    (hu : (toHomotopy A).map u = (toHomotopy A).map 0) :
    ∃ r : Mod.cone u ⟶ N, Mod.coneIncl u ≫ r = 𝟙 N :=
  Mod.exists_coneIncl_comp_eq u (𝟙 N) (((functor_map_eq_iff _ _).1 hu).congr fun m => by simp)

/-- The projection of the cone of a null-homotopic morphism has a section. -/
theorem exists_section (u : M ⟶ N) (hu : (toHomotopy A).map u = (toHomotopy A).map 0) :
    ∃ s : Mod.suspension M ⟶ Mod.cone u, s ≫ Mod.coneProj u = 𝟙 (Mod.suspension M) := by
  obtain ⟨H, hH, he⟩ := (functor_map_eq_iff _ _).1 hu
  refine ⟨{
      toLinearMap := ((-Mod.coneSum H).prod LinearMap.id).comp
        (LinearMap.snd A.carrier (Mod.zero A).carrier (Fin (p - 1) → M.carrier))
      map_mem := fun e x hx => Submodule.mem_prod.2
        ⟨neg_mem (Mod.coneSum_mem hH (0 : M ⟶ Mod.zero A) e hx), (Submodule.mem_prod.1 hx).2⟩
      map_d := fun x => ?_ }, Mod.hom_ext fun _ =>
        Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl⟩
  refine Prod.ext ?_ rfl
  change -Mod.coneSum H ((Mod.cone (0 : M ⟶ Mod.zero A)).d x).2 =
    N.d (-Mod.coneSum H x.2) +
      ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then u.toLinearMap (x.2 i) else 0
  rw [map_neg, Mod.d_coneSum (0 : M ⟶ Mod.zero A) H x]
  simp only [← Mod.homotopySum_eq_commA]
  have : ∀ m, u.toLinearMap m = Mod.homotopySum H m := fun m => by
    simpa [Mod.homotopySum] using he m
  simp only [this]
  abel

/-- Property. A short exact sequence split over the algebra gives an exact triangle. -/
theorem isExactTriangle_split {W : Mod A} {ι : M ⟶ N} {v : N ⟶ W}
    {r : N.carrier →ₗ[A.carrier] M.carrier} {σ : W.carrier →ₗ[A.carrier] N.carrier}
    (hr : ∀ i, ∀ y ∈ N.grading i, r y ∈ M.grading i)
    (hσ : ∀ i, ∀ w ∈ W.grading i, σ w ∈ N.grading i) (hrι : ∀ x, r (ι.toLinearMap x) = x)
    (hvσ : ∀ w, v.toLinearMap (σ w) = w)
    (hsum : ∀ y, ι.toLinearMap (r y) + σ (v.toLinearMap y) = y) :
    ∃ w, IsExactTriple (toDerivedMap ι) (toDerivedMap v) w := by
  obtain ⟨φ, hv, hφ⟩ := Mod.exists_isIso_of_split hr hσ hrι hvσ hsum
  let c : toDerived W ≅ toDerived (Mod.cone ι) :=
    ((derivedQ A).mapIso (asIso ((toHomotopy A).map φ))).symm
  refine ⟨c.hom ≫ toDerivedMap (Mod.coneProj ι) ≫ (DerivedCategory.suspensionIso M).inv, M, N, ι,
    Iso.refl _, Iso.refl _, c, by simp, ?_, by simp⟩
  rw [Iso.refl_hom, Category.id_comp, ← hv]
  refine (Iso.comp_inv_eq ((derivedQ A).mapIso (asIso ((toHomotopy A).map φ)))).2 ?_
  exact ((congrArg (derivedQ A).map ((toHomotopy A).map_comp _ _)).trans
    ((derivedQ A).map_comp _ _))

/-- Value. An identity, the zero map to zero and the zero map out of it form an exact triangle:
the cone of an identity is zero. -/
theorem isExactTriangle_id :
    IsExactTriple (toDerivedMap (𝟙 M)) (toDerivedMap (0 : M ⟶ Mod.zero A))
      (toDerivedMap (0 : Mod.zero A ⟶ Mod.suspension M) ≫
        (DerivedCategory.suspensionIso M).inv) := by
  let e : (toHomotopy A).obj (Mod.zero A) ≅ (toHomotopy A).obj (Mod.cone (𝟙 M)) :=
    { hom := (toHomotopy A).map 0
      inv := (toHomotopy A).map 0
      hom_inv_id := by
        rw [← Functor.map_comp, ← (toHomotopy A).map_id]
        exact congrArg _ (Mod.hom_ext fun x =>
          Subsingleton.elim (α := (Mod.zero A).carrier) _ _)
      inv_hom_id := by
        rw [← Functor.map_comp, ← (toHomotopy A).map_id, eq_comm, functor_map_eq_iff]
        exact (Mod.isNullHomotopic_cone_id M).congr fun x => by simp }
  refine ⟨M, M, 𝟙 M, Iso.refl _, Iso.refl _, (derivedQ A).mapIso e, by simp, ?_, ?_⟩
  · rw [Iso.refl_hom, Category.id_comp]
    refine ((derivedQ A).map_comp _ _).symm.trans (congrArg (derivedQ A).map ?_)
    rw [← Functor.map_comp, functor_map_eq_iff]
    exact ((Mod.isNullHomotopic_cone_id M).comp_right (Mod.coneIncl (𝟙 M)).toLinearMap
      (Mod.coneIncl (𝟙 M)).map_mem (Mod.coneIncl (𝟙 M)).map_d).neg.congr fun x => by simp
  · rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    refine Eq.trans (congrArg (derivedQ A).map ((congrArg (toHomotopy A).map
      (Mod.hom_ext fun x => ?_)).trans ((toHomotopy A).map_comp _ _))) ((derivedQ A).map_comp _ _)
    simp

/-- Property. Every morphism of the derived category is the first map of an exact triangle. -/
theorem isExactTriangle_first {X Y : DerivedCategory A} (φ : X ⟶ Y) :
    ∃ (Z : DerivedCategory A) (g : Y ⟶ Z) (h : Z ⟶ (DerivedCategory.suspension A).obj X),
      IsExactTriple φ g h :=
  FurtherTheory.PDGTriangle.exists_isExactTriple_first φ

/-- Property. A standard triangle turned by one step is exact, its third map being minus the
suspension of the first. -/
theorem isExactTriangle_rotate (u : M ⟶ N) :
    IsExactTriple (toDerivedMap (Mod.coneIncl u))
      (toDerivedMap (Mod.coneProj u) ≫ (DerivedCategory.suspensionIso M).inv)
      ((DerivedCategory.suspension A).map (toDerivedMap (-u))) :=
  FurtherTheory.PDGTriangle.isExactTriple_rotate u

/-- Property. A square of p-DG modules that commutes up to homotopy extends to a morphism of the
standard triangles. -/
theorem exists_morphism_of_square {M' N' : Mod A} {u : M ⟶ N} {u' : M' ⟶ N'} (a : M ⟶ M')
    (b : N ⟶ N') (h : (toHomotopy A).map (u ≫ b) = (toHomotopy A).map (a ≫ u')) :
    ∃ c : toDerived (Mod.cone u) ⟶ toDerived (Mod.cone u'),
      toDerivedMap (Mod.coneIncl u) ≫ c = toDerivedMap b ≫ toDerivedMap (Mod.coneIncl u') ∧
        c ≫ toDerivedMap (Mod.coneProj u') =
          toDerivedMap (Mod.coneProj u) ≫ toDerivedMap (Mod.suspensionMap a) := by
  obtain ⟨c, hc, hc'⟩ := FurtherTheory.PDGTriangle.exists_coneMap a b h
  refine ⟨toDerivedMap c, ?_, ?_⟩
  · rw [← FurtherTheory.PDGTriangle.toDerivedMap_comp, hc,
      FurtherTheory.PDGTriangle.toDerivedMap_comp]
  · rw [← FurtherTheory.PDGTriangle.toDerivedMap_comp, hc',
      FurtherTheory.PDGTriangle.toDerivedMap_comp]

/-- A sextuple of the homotopy category isomorphic there to a standard triangle. -/
def IsHomotopyExact {X Y Z : Mod A} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ Mod.suspension X) : Prop :=
  ∃ (M N : Mod A) (u : M ⟶ N) (a : (toHomotopy A).obj X ≅ (toHomotopy A).obj M)
    (b : (toHomotopy A).obj Y ≅ (toHomotopy A).obj N)
    (c : (toHomotopy A).obj Z ≅ (toHomotopy A).obj (Mod.cone u)),
    (toHomotopy A).map f ≫ b.hom = a.hom ≫ (toHomotopy A).map u ∧
      (toHomotopy A).map g ≫ c.hom = b.hom ≫ (toHomotopy A).map (Mod.coneIncl u) ∧
        (toHomotopy A).map h ≫ (HomotopyCategory.suspension A).map a.hom =
          c.hom ≫ (toHomotopy A).map (Mod.coneProj u)

/-- Property. The exact triangles of the derived category are the sextuples isomorphic there to
the images of those of the homotopy category. -/
theorem isExactTriangle_iff_exists_homotopy {X Y Z : DerivedCategory A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ (DerivedCategory.suspension A).obj X} :
    IsExactTriple f g h ↔ ∃ (X' Y' Z' : Mod A) (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
      (h' : Z' ⟶ Mod.suspension X') (a : X ≅ toDerived X') (b : Y ≅ toDerived Y')
      (c : Z ≅ toDerived Z'), IsHomotopyExact f' g' h' ∧
        f ≫ b.hom = a.hom ≫ toDerivedMap f' ∧ g ≫ c.hom = b.hom ≫ toDerivedMap g' ∧
          h ≫ (DerivedCategory.suspension A).map a.hom ≫ (DerivedCategory.suspensionIso X').hom =
            c.hom ≫ toDerivedMap h' := by
  constructor
  · rintro ⟨M, N, u, a, b, c, hf, hg, hh⟩
    exact ⟨M, N, Mod.cone u, u, Mod.coneIncl u, Mod.coneProj u, a, b, c,
      ⟨M, N, u, Iso.refl _, Iso.refl _, Iso.refl _, by simp, by simp, by
        refine (congrArg ((toHomotopy A).map (Mod.coneProj u) ≫ ·) ?_).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)
        exact (HomotopyCategory.suspension A).map_id _⟩, hf, hg, hh⟩
  · rintro ⟨X', Y', Z', f', g', h', a, b, c, ⟨M, N, u, a', b', c', hf', hg', hh'⟩, hf, hg, hh⟩
    let A' : toDerived X' ≅ toDerived M := (derivedQ A).mapIso a'
    let B' : toDerived Y' ≅ toDerived N := (derivedQ A).mapIso b'
    let C' : toDerived Z' ≅ toDerived (Mod.cone u) := (derivedQ A).mapIso c'
    have ef : toDerivedMap f' ≫ B'.hom = A'.hom ≫ toDerivedMap u :=
      ((derivedQ A).map_comp _ _).symm.trans
        ((congrArg (derivedQ A).map hf').trans ((derivedQ A).map_comp _ _))
    have eg : toDerivedMap g' ≫ C'.hom = B'.hom ≫ toDerivedMap (Mod.coneIncl u) :=
      ((derivedQ A).map_comp _ _).symm.trans
        ((congrArg (derivedQ A).map hg').trans ((derivedQ A).map_comp _ _))
    have eh : toDerivedMap h' ≫ (DerivedCategory.suspensionIso X').inv ≫
        (DerivedCategory.suspension A).map A'.hom ≫ (DerivedCategory.suspensionIso M).hom =
          C'.hom ≫ toDerivedMap (Mod.coneProj u) := by
      refine Eq.trans ?_ (((derivedQ A).map_comp _ _).symm.trans
        ((congrArg (derivedQ A).map hh').trans ((derivedQ A).map_comp _ _)))
      exact congrArg (toDerivedMap h' ≫ ·)
        ((Category.id_comp _).trans (Category.comp_id _))
    refine ⟨M, N, u, a ≪≫ A', b ≪≫ B', c ≪≫ C', ?_, ?_, ?_⟩
    · rw [Iso.trans_hom, Iso.trans_hom, reassoc_of% hf, ef, Category.assoc]
    · rw [Iso.trans_hom, Iso.trans_hom, reassoc_of% hg, eg, Category.assoc]
    · rw [Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Category.assoc c.hom, ← eh,
        ← reassoc_of% hh]
      simp

/-- Example. The triangle of a morphism to zero: `M → 0 → M[1]` with minus the identity. -/
theorem isExactTriangle_neg_id :
    IsExactTriple (toDerivedMap (0 : M ⟶ Mod.zero A))
      (toDerivedMap (0 : Mod.zero A ⟶ Mod.suspension M))
      (toDerivedMap (-𝟙 (Mod.suspension M)) ≫ (DerivedCategory.suspensionIso M).inv) := by
  let σ : Mod.suspension M ≅ Mod.cone (0 : M ⟶ Mod.zero A) :=
    { hom := -𝟙 (Mod.suspension M), inv := -𝟙 (Mod.suspension M)
      hom_inv_id := Mod.hom_ext fun x => neg_neg x
      inv_hom_id := Mod.hom_ext fun x => neg_neg x }
  refine ⟨M, Mod.zero A, 0, Iso.refl _, Iso.refl _,
    (toHomotopy A ⋙ derivedQ A).mapIso σ, by simp, ?_, ?_⟩
  · rw [Iso.refl_hom, Category.id_comp]
    exact (FurtherTheory.PDGTriangle.toDerivedMap_comp _ _).symm.trans (congrArg toDerivedMap
      (Mod.hom_ext fun x => by
        rw [Subsingleton.elim (α := (Mod.zero A).carrier) x 0, map_zero, map_zero]))
  · rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    refine Eq.trans ?_ (FurtherTheory.PDGTriangle.toDerivedMap_comp σ.hom
      (Mod.coneProj (0 : M ⟶ Mod.zero A)))
    exact congrArg toDerivedMap (Mod.hom_ext fun x =>
      Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl)

/-- Property. A quasi-isomorphism is the first map of an exact triangle with third vertex zero. -/
theorem isExactTriangle_quasiIso {f : M ⟶ N} (hf : IsQuasiIso f) :
    IsExactTriple (toDerivedMap f) (toDerivedMap (0 : N ⟶ Mod.zero A))
      (toDerivedMap (0 : Mod.zero A ⟶ Mod.suspension M) ≫
        (DerivedCategory.suspensionIso M).inv) := by
  have := FurtherTheory.PDGTriangle.isIso_toDerivedMap hf
  have h := isExactTriangle_of_iso (Iso.refl _) (asIso (toDerivedMap f)).symm (Iso.refl _)
    (isExactTriangle_id (M := M))
  have hid : toDerivedMap (𝟙 M) = 𝟙 _ := FurtherTheory.PDGTriangle.toDerivedMap_id M
  have hz : inv (toDerivedMap f) ≫ toDerivedMap (0 : M ⟶ Mod.zero A) =
      toDerivedMap (0 : N ⟶ Mod.zero A) := by
    rw [IsIso.inv_comp_eq, ← FurtherTheory.PDGTriangle.toDerivedMap_comp]
    exact congrArg toDerivedMap
      (Mod.hom_ext fun _ => Subsingleton.elim (α := (Mod.zero A).carrier) _ _)
  simpa [hid, hz] using h

end General

section Cohomology

open FurtherTheory.PDGTriangle

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} {M N : Mod A}

/-- Property. Over a field the morphisms inverted in the derived category are those bijective on
slash cohomology. -/
theorem quasiIso_iff_slash (f : M ⟶ N) :
    IsQuasiIso f ↔
      ∀ j, j + 2 ≤ p → Function.Bijective (slashMap (Mod.Hom.base f) f.map_d j) :=
  isQuasiIso_iff_bijective_slash f

/-- Property. Over a field the morphisms inverted in the derived category are those bijective on
backslash cohomology. -/
theorem quasiIso_iff_backslash (f : M ⟶ N) :
    IsQuasiIso f ↔
      ∀ j, j + 2 ≤ p → Function.Bijective (backslashMap (Mod.Hom.base f) f.map_d j) :=
  isQuasiIso_iff_bijective_backslash f

end Cohomology

/-- Property. Over a field every short exact sequence of p-DG modules, split over the algebra or
not, gives an exact triangle of the derived category. -/
theorem isExactTriangle_shortExact {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {δ : ℤ} {A : Alg k p δ} {M N W : Mod A} {ι : M ⟶ N} {v : N ⟶ W}
    (hι : Function.Injective ι.toLinearMap) (hv : Function.Surjective v.toLinearMap)
    (hex : ∀ y, v.toLinearMap y = 0 ↔ ∃ x, ι.toLinearMap x = y) :
    ∃ w, IsExactTriple (toDerivedMap ι) (toDerivedMap v) w :=
  exists_isExactTriple_of_shortExact hι hv hex

/-- Property. Over any ring of scalars the sequences that split over it, degree by degree, give
exact triangles. -/
theorem isExactTriangle_split_base {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {δ : ℤ} {A : Alg k p δ} {M N W : Mod A} {ι : M ⟶ N} {v : N ⟶ W}
    {r : N.carrier →ₗ[k] M.carrier} {σ : W.carrier →ₗ[k] N.carrier}
    (hr : ∀ i, ∀ y ∈ N.grading i, r y ∈ M.grading i)
    (hσ : ∀ i, ∀ w ∈ W.grading i, σ w ∈ N.grading i) (hrι : ∀ x, r (ι.toLinearMap x) = x)
    (hvσ : ∀ w, v.toLinearMap (σ w) = w)
    (hsum : ∀ y, ι.toLinearMap (r y) + σ (v.toLinearMap y) = y) :
    ∃ w, IsExactTriple (toDerivedMap ι) (toDerivedMap v) w :=
  exists_isExactTriple_of_split hr hσ hrι hvσ hsum

/-- The scalars of `base` are the field. -/
theorem bijective_algebraMap : Function.Bijective (algebraMap (ZMod 2) base.carrier) :=
  ⟨fun _ _ h => h, fun c => ⟨c, rfl⟩⟩

/-- Over the field the maps equal in the derived category are homotopic. -/
theorem toHomotopy_eq {M N : Mod base} {f g : M ⟶ N} (h : toDerivedMap f = toDerivedMap g) :
    (toHomotopy base).map f = (toHomotopy base).map g :=
  have := Ground.isEquivalence_derivedQ bijective_algebraMap
  (derivedQ base).map_injective h

/-- The identity of a module with zero differential is not null-homotopic, unless it is zero. -/
theorem id_ne_zero {M : Mod base} (hd : M.d = 0) {m : M.carrier} (hm : m ≠ 0) :
    (toHomotopy base).map (𝟙 M) ≠ (toHomotopy base).map 0 := fun h => by
  obtain ⟨H, -, he⟩ := (functor_map_eq_iff _ _).1 h
  apply hm
  simpa [hd, Finset.sum_range_succ] using he m

/-- The identity of the zero module is zero. -/
theorem id_nil : (toHomotopy base).map (𝟙 nil) = (toHomotopy base).map 0 :=
  congrArg _ (Mod.hom_ext fun _ => Subsingleton.elim _ _)

/-- Isomorphic objects of the derived category are zero together. -/
theorem id_eq_zero_of_iso {M N : Mod base} (e : toDerived M ≅ toDerived N)
    (h : (toHomotopy base).map (𝟙 N) = (toHomotopy base).map 0) :
    (toHomotopy base).map (𝟙 M) = (toHomotopy base).map 0 := by
  obtain ⟨i⟩ := Ground.nonempty_iso_of_toDerived_iso bijective_algebraMap e
  have hN : i.inv ≫ i.hom = 0 :=
    i.inv_hom_id.trans (((toHomotopy base).map_id _).symm.trans
      (h.trans ((toHomotopy base).map_zero _ _)))
  have hM : i.hom ≫ i.inv = 0 := by
    rw [← Category.comp_id i.hom, ← i.inv_hom_id, hN, Limits.comp_zero, Limits.zero_comp]
  exact (((toHomotopy base).map_id _).trans i.hom_inv_id.symm).trans
    (hM.trans ((toHomotopy base).map_zero _ _).symm)

/-- Any morphism after the image of zero is the image of zero. -/
theorem zero_comp_map {M N P : Mod base} (φ : toDerived N ⟶ toDerived P) :
    toDerivedMap (0 : M ⟶ N) ≫ φ = toDerivedMap 0 := by
  have := Ground.isEquivalence_derivedQ bijective_algebraMap
  obtain ⟨ψ, rfl⟩ := (derivedQ base).map_surjective φ
  refine ((derivedQ base).map_comp _ _).symm.trans (congrArg (derivedQ base).map ?_)
  exact ((congrArg (· ≫ ψ) ((toHomotopy base).map_zero M N)).trans Limits.zero_comp).trans
    ((toHomotopy base).map_zero M P).symm

/-- Any morphism before the image of zero is the image of zero. -/
theorem comp_map_zero {M N P : Mod base} (φ : toDerived M ⟶ toDerived N) :
    φ ≫ toDerivedMap (0 : N ⟶ P) = toDerivedMap 0 := by
  have := Ground.isEquivalence_derivedQ bijective_algebraMap
  obtain ⟨ψ, rfl⟩ := (derivedQ base).map_surjective φ
  refine ((derivedQ base).map_comp _ _).symm.trans (congrArg (derivedQ base).map ?_)
  exact ((congrArg (ψ ≫ ·) ((toHomotopy base).map_zero N P)).trans Limits.comp_zero).trans
    ((toHomotopy base).map_zero M P).symm

/-- A morphism that becomes zero along isomorphisms is null-homotopic. -/
theorem toHomotopy_eq_zero {M N M' N' : Mod base} (a : toDerived M' ≅ toDerived M)
    (b : toDerived N' ≅ toDerived N) {u : M ⟶ N}
    (he : toDerivedMap (0 : M' ⟶ N') ≫ b.hom = a.hom ≫ toDerivedMap u) :
    (toHomotopy base).map u = (toHomotopy base).map 0 :=
  toHomotopy_eq (((Iso.eq_inv_comp a).2 (he.symm.trans (zero_comp_map b.hom))).trans
    (comp_map_zero a.inv))

/-- Non-example. With both vertices a point, the third zero and the first map zero, the triangle
is not exact, though with the identity as first map it is. -/
theorem not_isExactTriangle_zero_first (g : toDerived point ⟶ toDerived nil)
    (h : toDerived nil ⟶ (DerivedCategory.suspension base).obj (toDerived point)) :
    ¬ IsExactTriple (toDerivedMap (0 : point ⟶ point)) g h := fun ht => by
  obtain ⟨M, N, u, a, b, c, hf, -, -⟩ := ht
  have hu := toHomotopy_eq_zero a b hf
  obtain ⟨r, hr⟩ := exists_retraction u hu
  refine id_ne_zero (M := point) rfl (m := (1 : ZMod 2)) one_ne_zero
    (id_eq_zero_of_iso b ?_)
  have hC : 𝟙 ((toHomotopy base).obj (Mod.cone u)) = 0 := by
    exact ((toHomotopy base).map_id _).symm.trans
      ((id_eq_zero_of_iso c.symm id_nil).trans ((toHomotopy base).map_zero _ _))
  rw [Functor.map_zero, ← hr, Functor.map_comp,
    ← Category.id_comp ((toHomotopy base).map r), hC, Limits.zero_comp, Limits.comp_zero]

/-- Non-example. With the vertices zero, a point and a point, the second map cannot be zero. -/
theorem not_isExactTriangle_zero_second
    (h : toDerived point ⟶ (DerivedCategory.suspension base).obj (toDerived nil)) :
    ¬ IsExactTriple (toDerivedMap (0 : nil ⟶ point)) (toDerivedMap (0 : point ⟶ point)) h :=
  fun ht => by
  obtain ⟨M, N, u, a, b, c, hf, hg, -⟩ := ht
  have hu := toHomotopy_eq_zero a b hf
  have hi := toHomotopy_eq_zero b c hg
  obtain ⟨r, hr⟩ := exists_retraction u hu
  refine id_ne_zero (M := point) rfl (m := (1 : ZMod 2)) one_ne_zero
    (id_eq_zero_of_iso b ?_)
  rw [Functor.map_zero, ← hr, Functor.map_comp, hi, Functor.map_zero, Limits.zero_comp]

/-- Non-example. With the vertices a point, zero and the suspended point, the third map cannot be
zero. -/
theorem not_isExactTriangle_zero_third :
    ¬ IsExactTriple (toDerivedMap (0 : point ⟶ nil))
      (toDerivedMap (0 : nil ⟶ Mod.suspension point))
      (toDerivedMap (0 : Mod.suspension point ⟶ Mod.suspension point) ≫
        (DerivedCategory.suspensionIso point).inv) := fun ht => by
  obtain ⟨M, N, u, a, b, c, hf, -, hh⟩ := ht
  have hu := toHomotopy_eq_zero a b hf
  have hp := toHomotopy_eq_zero (u := Mod.coneProj u) c
    ((DerivedCategory.suspensionIso point).symm ≪≫
      (DerivedCategory.suspension base).mapIso a ≪≫ DerivedCategory.suspensionIso M)
    (by simpa using hh)
  obtain ⟨s, hs⟩ := exists_section u hu
  refine id_ne_zero (M := Mod.suspension point)
    (m := ((0 : (Mod.zero base).carrier), fun _ => (1 : ZMod 2))) ?_ ?_
    (id_eq_zero_of_iso
      ((DerivedCategory.suspensionIso point).symm ≪≫
        (DerivedCategory.suspension base).mapIso a ≪≫ DerivedCategory.suspensionIso M) ?_)
  · refine LinearMap.ext fun x =>
      Prod.ext (Subsingleton.elim (α := (Mod.zero base).carrier) _ _) (funext fun l => ?_)
    obtain rfl : l = 0 := Fin.ext (by omega)
    rfl
  · exact fun h => one_ne_zero (congrFun (congrArg Prod.snd h) 0)
  · rw [Functor.map_zero, ← hs, Functor.map_comp, hp, Functor.map_zero, Limits.comp_zero]

section Derived

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

/-- Multiplication by a central cycle of degree one, as a morphism to the module shifted down. -/
def mulBy (M : Mod A) (e : A.carrier) (he : e ∈ A.grading 1) (hc : ∀ a, e * a = a * e)
    (hd : A.d e = 0) : M ⟶ Mod.shift M (-1) where
  toLinearMap :=
    { toFun := fun m => (e • m : M.carrier)
      map_add' := fun a b => smul_add e a b
      map_smul' := fun a m => by
        show e • (a • m : M.carrier) = a • (e • m : M.carrier)
        rw [smul_smul, smul_smul, hc] }
  map_mem i m hm := by
    show (e • m : M.carrier) ∈ M.grading (i - -1)
    rw [sub_neg_eq_add, add_comm]
    exact M.smul_mem he hm
  map_d m := by
    show e • M.d m = M.d (e • m)
    rw [M.leibniz, hd, zero_smul, zero_add]

/-- Multiplication by a central cycle of square zero, as a morphism to its kernel. -/
def mulByKer (M : Mod A) (e : A.carrier) (he : e ∈ A.grading 1) (hc : ∀ a, e * a = a * e)
    (hd : A.d e = 0) (h2 : e * e = 0) : M ⟶ Mod.shift (Mod.ker (mulBy M e he hc hd)) (-1) where
  toLinearMap :=
    { toFun := fun m => (⟨(e • m : M.carrier), by
        show e • (e • m : M.carrier) = 0
        rw [smul_smul, h2, zero_smul]⟩ : LinearMap.ker (mulBy M e he hc hd).toLinearMap)
      map_add' := fun a b => Subtype.ext (smul_add e a b)
      map_smul' := fun a m => Subtype.ext ((mulBy M e he hc hd).toLinearMap.map_smul a m) }
  map_mem i m hm := (mulBy M e he hc hd).map_mem i m hm
  map_d m := Subtype.ext ((mulBy M e he hc hd).map_d m)

/-- Example. If the kernel of multiplication by such a cycle is its image, then the short exact
sequence `ker e → M → ker e` that it gives is exact in the derived category, and it has no section
linear over the algebra unless `e M = 0`. -/
theorem isExactTriangle_mulBy (M : Mod A) (e : A.carrier) (he : e ∈ A.grading 1)
    (hc : ∀ a, e * a = a * e) (hd : A.d e = 0) (h2 : e * e = 0)
    (hker : ∀ m : M.carrier, e • m = 0 → ∃ n, e • n = m) {m₀ : M.carrier} (h0 : e • m₀ ≠ 0) :
    (¬ ∃ s : (Mod.shift (Mod.ker (mulBy M e he hc hd)) (-1)).carrier →ₗ[A.carrier] M.carrier,
        ∀ c, (mulByKer M e he hc hd h2).toLinearMap (s c) = c) ∧
      ∃ w, IsExactTriple (toDerivedMap (Mod.kerι (mulBy M e he hc hd)))
        (toDerivedMap (mulByKer M e he hc hd h2)) w := by
  refine ⟨fun ⟨s, hs⟩ => ?_, isExactTriangle_shortExact (Mod.kerι_injective _)
    (fun c => ?_) (fun y => ?_)⟩
  · let c := (mulByKer M e he hc hd h2).toLinearMap m₀
    have hec : e • c = 0 := by
      refine Subtype.ext ?_
      show e • (e • m₀ : M.carrier) = 0
      rw [smul_smul, h2, zero_smul]
    have h1 : e • s c = 0 := by rw [← map_smul, hec, map_zero]
    exact h0 ((congrArg Subtype.val (hs c)).symm.trans h1)
  · obtain ⟨c, hc'⟩ := c
    obtain ⟨n, hn⟩ := hker c hc'
    exact ⟨n, Subtype.ext hn⟩
  · rw [Mod.exists_kerι_eq_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Example. The short exact sequence `εD → D → εD` over the dual numbers, with the differential
`ε` on the middle term, has no section linear over them and gives an exact triangle. -/
theorem isExactTriangle_nonsplit : ∃ (A : Alg Fixture.K 2 1) (X Y W : Mod A) (ι : X ⟶ Y)
    (v : Y ⟶ W), Function.Injective ι.toLinearMap ∧ Function.Surjective v.toLinearMap ∧
      (∀ y, v.toLinearMap y = 0 ↔ ∃ x, ι.toLinearMap x = y) ∧
        (¬ ∃ s : W.carrier →ₗ[A.carrier] Y.carrier, ∀ c, v.toLinearMap (s c) = c) ∧
          ∃ w, IsExactTriple (toDerivedMap ι) (toDerivedMap v) w := by
  have he : (DualNumber.eps : Fixture.D) ∈ Fixture.dualGrading 1 :=
    Fixture.mem_dualGrading.2 (by simp)
  have hc : ∀ a : Fixture.D, DualNumber.eps * a = a * DualNumber.eps := fun a => mul_comm _ a
  have hd : Fixture.dualAlg.d (DualNumber.eps : Fixture.D) = 0 := rfl
  have h2 : (DualNumber.eps : Fixture.D) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  have hker : ∀ m : Fixture.D, (DualNumber.eps : Fixture.D) * m = 0 →
      ∃ n, (DualNumber.eps : Fixture.D) * n = m := fun m hm => by
    have h := congrArg TrivSqZeroExt.snd hm
    simp at h
    exact ⟨TrivSqZeroExt.inl m.snd, TrivSqZeroExt.ext (by simp [h]) (by simp)⟩
  obtain ⟨hns, hw⟩ := isExactTriangle_mulBy (A := Fixture.dualAlg) Fixture.twistMod
    (DualNumber.eps : Fixture.D) he hc hd h2 hker (m₀ := (1 : Fixture.D))
    (fun h => by
      have h' : (DualNumber.eps : Fixture.D) * 1 = 0 := h
      simpa using congrArg TrivSqZeroExt.snd h')
  refine ⟨_, _, _, _, _, _, Mod.kerι_injective _, fun c => ?_, fun y => ?_, hns, hw⟩
  swap
  · rw [Mod.exists_kerι_eq_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  obtain ⟨c, hc'⟩ := c
  obtain ⟨n, hn⟩ := hker c hc'
  exact ⟨n, Subtype.ext hn⟩

/-- The zero morphism to that module is a quasi-isomorphism. -/
theorem isQuasiIso_zero_twistMod :
    IsQuasiIso (0 : Mod.zero Fixture.dualAlg ⟶ Fixture.twistMod) := by
  refine ⟨0, fun _ _ _ => zero_mem _, fun _ => by simp,
    IsNullHomotopic.zero.congr fun _ => Subsingleton.elim (α := (Mod.zero _).carrier) _ _,
    ⟨-((Algebra.linearMap Fixture.K Fixture.D).comp
      (TrivSqZeroExt.sndHom Fixture.K Fixture.K)), fun i m hm => neg_mem ?_, fun m => ?_⟩⟩
  · show TrivSqZeroExt.inl (m : Fixture.D).snd ∈ Fixture.dualGrading (i - ((2 : ℤ) - 1) * 1)
    change (m : Fixture.D) ∈ Fixture.dualGrading i at hm
    rw [Fixture.mem_dualGrading] at hm ⊢
    exact ⟨fun h => by rw [hm.2 (by simpa using h)]; rfl, fun h => absurd (by simp) h⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

/-- Example. A module that is contractible over the scalars but not over the algebra forms an exact
triangle with two zero vertices. -/
theorem isExactTriangle_acyclic :
    ∃ w, IsExactTriple (toDerivedMap (0 : Mod.zero Fixture.dualAlg ⟶ Fixture.twistMod))
      (toDerivedMap (0 : Fixture.twistMod ⟶ Mod.zero Fixture.dualAlg)) w := by
  have := FurtherTheory.PDGTriangle.isIso_toDerivedMap isQuasiIso_zero_twistMod
  let e := asIso (toDerivedMap (0 : Mod.zero Fixture.dualAlg ⟶ Fixture.twistMod))
  obtain ⟨w, hw⟩ := isExactTriangle_split_base
    (ι := (0 : Mod.zero Fixture.dualAlg ⟶ Fixture.twistMod)) (v := 𝟙 Fixture.twistMod) (r := 0)
    (σ := LinearMap.id) (fun _ _ _ => zero_mem _) (fun _ _ h => h)
    (fun _ => Subsingleton.elim (α := (Mod.zero _).carrier) _ _) (fun _ => rfl)
    (fun y => by rw [LinearMap.zero_apply, map_zero, zero_add]; rfl)
  refine ⟨e.hom ≫ w, ?_⟩
  have := isExactTriangle_of_iso (Iso.refl _) (Iso.refl _) e hw
  have hg : toDerivedMap (𝟙 Fixture.twistMod) ≫ e.inv =
      toDerivedMap (0 : Fixture.twistMod ⟶ Mod.zero Fixture.dualAlg) := by
    have hid : toDerivedMap (𝟙 Fixture.twistMod) = 𝟙 _ :=
      (congrArg (derivedQ _).map ((toHomotopy _).map_id _)).trans ((derivedQ _).map_id _)
    rw [hid, Category.id_comp]
    refine Iso.inv_ext ?_
    refine ((derivedQ _).map_comp _ _).symm.trans ((congrArg (derivedQ _).map
      ((toHomotopy _).map_comp _ _).symm).trans ?_)
    refine Eq.trans (congrArg (fun f => (derivedQ Fixture.dualAlg).map ((toHomotopy _).map f))
      (Mod.hom_ext (g := 𝟙 (Mod.zero Fixture.dualAlg))
        fun _ => Subsingleton.elim (α := (Mod.zero _).carrier) _ _)) ?_
    exact (congrArg (derivedQ _).map ((toHomotopy _).map_id (Mod.zero Fixture.dualAlg))).trans
      ((derivedQ _).map_id _)
  simpa [hg] using this

/-- Non-example. That module is not zero in the homotopy category, so the triangle with it and
two zero vertices is none of the homotopy category. -/
theorem acyclic_ne_zero :
    (toHomotopy Fixture.dualAlg).map (𝟙 Fixture.twistMod) ≠ (toHomotopy Fixture.dualAlg).map 0 :=
  fun h => by
  obtain ⟨H, -, he⟩ := (functor_map_eq_iff _ _).1 h
  have h1 := congrArg TrivSqZeroExt.fst (he (1 : Fixture.D))
  have hH : ∀ x : Fixture.D, (H (DualNumber.eps * x) : Fixture.D) =
      DualNumber.eps * (H x : Fixture.D) := fun x => map_smul H (DualNumber.eps : Fixture.D) x
  simp [Finset.sum_range_succ] at h1
  have hε := hH 1
  rw [mul_one] at hε
  rw [hε] at h1
  simp at h1

/-- Non-example. The derived category is not the homotopy category: a quasi-isomorphism that is
invertible in the first is not invertible in the second, so the localisation is no equivalence. -/
theorem quasiIso_not_invertible_in_homotopy :
    ∃ (A : Alg Fixture.K 2 1) (X Y : Mod A) (f : X ⟶ Y), IsQuasiIso f ∧
      IsIso (toDerivedMap f) ∧ ¬ IsIso ((toHomotopy A).map f) ∧ ¬ (derivedQ A).IsEquivalence := by
  have hq := isQuasiIso_zero_twistMod
  have hi := FurtherTheory.PDGTriangle.isIso_toDerivedMap hq
  have hn : ¬ IsIso ((toHomotopy _).map
      (0 : Mod.zero Fixture.dualAlg ⟶ Fixture.twistMod)) := fun h => by
    refine acyclic_ne_zero ?_
    rw [Functor.map_zero] at h ⊢
    rw [(toHomotopy _).map_id,
      ← IsIso.inv_hom_id (0 : (toHomotopy _).obj (Mod.zero Fixture.dualAlg) ⟶
        (toHomotopy _).obj Fixture.twistMod), Limits.comp_zero]
  refine ⟨_, _, _, _, hq, hi, hn, fun h => hn ?_⟩
  have : IsIso ((derivedQ _).map ((toHomotopy _).map
      (0 : Mod.zero Fixture.dualAlg ⟶ Fixture.twistMod))) := hi
  exact isIso_of_reflects_iso ((toHomotopy _).map
    (0 : Mod.zero Fixture.dualAlg ⟶ Fixture.twistMod)) (derivedQ _)

end Derived

section TwoStep

open FurtherTheory.PDGTriangle

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Example. At `p = 3`, `δ = 2` over `𝔽₃` the sequence `V₀ → V₁{-2} → V₀{-2}` gives an exact
triangle whose connecting map takes `y` to `-∂ ⊗ x`. -/
theorem isExactTriangle_twoStep :
    IsExactTriple (toDerivedMap (TwoStep.ι (ZMod 3) 3 2)) (toDerivedMap (TwoStep.q (ZMod 3) 3 2))
      (toDerivedMap (TwoStep.w (ZMod 3) 3 2) ≫
        (DerivedCategory.suspensionIso (TwoStep.point (ZMod 3) 3 2)).inv) :=
  TwoStep.isExactTriple (ZMod 3) 3 2 (by decide)

/-- Value. That connecting map takes `y` to minus the last component of the suspension. -/
theorem twoStep_connecting_value (i : Fin (3 - 1)) :
    ((TwoStep.w (ZMod 3) 3 2).toLinearMap (TwoStep.y (ZMod 3) 3 2)).2 i =
      if i.val + 1 = 3 - 1 then -TwoStep.idMap (ZMod 3) 3 2 (TwoStep.y (ZMod 3) 3 2) else 0 :=
  TwoStep.w_apply (ZMod 3) 3 2 i

/-- Non-example. With the opposite connecting map the same sextuple is not exact. -/
theorem not_isExactTriangle_twoStep_neg :
    ¬ IsExactTriple (toDerivedMap (TwoStep.ι (ZMod 3) 3 2))
      (toDerivedMap (TwoStep.q (ZMod 3) 3 2))
      (toDerivedMap (-TwoStep.w (ZMod 3) 3 2) ≫
        (DerivedCategory.suspensionIso (TwoStep.point (ZMod 3) 3 2)).inv) :=
  TwoStep.not_isExactTriple_neg (ZMod 3) 3 2 (by decide)

/-- Example. The suspension of the image of a module being the image of its suspension, the
connecting map `y ↦ -∂ ⊗ x` itself closes that sequence to an exact triangle. -/
theorem isExactTriangle_twoStep_bare :
    IsExactTriple (toDerivedMap (TwoStep.ι (ZMod 3) 3 2)) (toDerivedMap (TwoStep.q (ZMod 3) 3 2))
      (toDerivedMap (TwoStep.w (ZMod 3) 3 2)) := by
  have h := TwoStep.isExactTriple (ZMod 3) 3 2 (by decide)
  rw [DerivedCategory.suspensionIso, Iso.refl_inv] at h
  erw [Category.comp_id] at h
  exact h

/-- Non-example. The opposite of that connecting map closes no exact triangle. -/
theorem not_isExactTriangle_twoStep_neg_bare :
    ¬ IsExactTriple (toDerivedMap (TwoStep.ι (ZMod 3) 3 2))
      (toDerivedMap (TwoStep.q (ZMod 3) 3 2))
      (toDerivedMap (-TwoStep.w (ZMod 3) 3 2)) := fun h => by
  refine TwoStep.not_isExactTriple_neg (ZMod 3) 3 2 (by decide) ?_
  rw [DerivedCategory.suspensionIso, Iso.refl_inv]
  erw [Category.comp_id]
  exact h

end TwoStep

end TriangleSanity

end PDG

end
