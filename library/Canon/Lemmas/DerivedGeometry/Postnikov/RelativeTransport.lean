import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.InfinityCat.RelativeFibre
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Transport of relative fibres over animated algebras

Let `F` be a left fibration over animated algebras and `x` a point over an algebra `Q`. A diagram
of algebras with a vertex at `Q` has a space of points with value `x` there, natural in maps of
diagrams. For a map `f` of algebras over `Q` the triangle that it gives carries the components of
the relative fibre of its source to those of its target, functorially.

## Main definitions and results

* `DerivedGeometry.diagramSpace`, `DerivedGeometry.restrictDiagram`: the spaces, their maps.
* `DerivedGeometry.relTransport`, with `DerivedGeometry.relTransport_eq`,
  `DerivedGeometry.relTransport_id`, `DerivedGeometry.relTransport_comp`: the transport.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat CommDGAlgCat
open SSet (leftFibrations)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Q : CommDGAlgCat.{u} k}
  {J J' J'' : Type} [SmallCategory J] [SmallCategory J'] [SmallCategory J'']
  {F : Over (animatedAlgebras k : SSet.{u + 1})}
  (x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) (resolvedPoint Q)))

/-- The points over a diagram of algebras with value `x` at a vertex over `Q`. -/
abbrev diagramSpace (D : J ⥤ CommDGAlgCat.{u} k) {t : J} (ht : D.obj t = Q) : SSet.{u + 1} :=
  relFibre (v := ComposableArrows.mk₀ (AsSmall.up.obj t)) (p := resolvedDiagram D)
    ((resolvedDiagram_app D t).trans (congrArg resolvedPoint ht)) F x

/-- A map of shapes, made small. -/
abbrev shapeMap (φ : J' ⥤ J) :
    (nerve (AsSmall.{u + 1} J') : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} J) :=
  nerveMap (AsSmall.down ⋙ φ ⋙ AsSmall.up)

omit [Algebra ℚ k] in
/-- Maps of shapes at a vertex. -/
theorem shapeMap_app (φ : J' ⥤ J) {t' : J'} {t : J} (hv : φ.obj t' = t) :
    (shapeMap.{u} φ).app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj t')) =
      ComposableArrows.mk₀ (AsSmall.up.obj t) := by
  subst hv
  exact nerveMap_app_mk₀ _ _

variable {D : J ⥤ CommDGAlgCat.{u} k} {D' : J' ⥤ CommDGAlgCat.{u} k}
  {D'' : J'' ⥤ CommDGAlgCat.{u} k} {t : J} {t' : J'} {t'' : J''}

/-- Resolved diagrams restrict along maps of shapes. -/
theorem shapeMap_resolvedDiagram (φ : J' ⥤ J) (h : φ ⋙ D = D') :
    shapeMap φ ≫ resolvedDiagram D = resolvedDiagram D' := by
  subst h
  rfl

variable (ht : D.obj t = Q) (ht' : D'.obj t' = Q) (ht'' : D''.obj t'' = Q)

/-- Restriction along a map of shapes. -/
def restrictDiagram (φ : J' ⥤ J) (h : φ ⋙ D = D') (hv : φ.obj t' = t) :
    diagramSpace x D ht ⟶ diagramSpace x D' ht' :=
  relFibre.restrict _ x (shapeMap φ) (shapeMap_resolvedDiagram φ h) (shapeMap_app φ hv) _

/-- Restrictions compose. -/
theorem restrictDiagram_comp (φ : J' ⥤ J) (h : φ ⋙ D = D') (hv : φ.obj t' = t)
    (φ' : J'' ⥤ J') (h' : φ' ⋙ D' = D'') (hv' : φ'.obj t'' = t') (χ : J'' ⥤ J)
    (hχ : φ' ⋙ φ = χ) (hχD : χ ⋙ D = D'') (hχv : χ.obj t'' = t) :
    restrictDiagram x ht ht' φ h hv ≫ restrictDiagram x ht' ht'' φ' h' hv' =
      restrictDiagram x ht ht'' χ hχD hχv := by
  subst hχ
  exact relFibre.restrict_restrict _ _ _ _ _ _ _ _ _ _

/-- Two composites of restrictions agree when the maps of shapes do. -/
theorem restrictDiagram_square {I : Type} [SmallCategory I] {E : I ⥤ CommDGAlgCat.{u} k} {i : I}
    {hi : E.obj i = Q} {φ : J' ⥤ J} {h : φ ⋙ D = D'} {hv : φ.obj t' = t} {φ' : J'' ⥤ J'}
    {h' : φ' ⋙ D' = D''} {hv' : φ'.obj t'' = t'} {ψ : I ⥤ J} {g : ψ ⋙ D = E} {gv : ψ.obj i = t}
    {ψ' : J'' ⥤ I} {g' : ψ' ⋙ E = D''} {gv' : ψ'.obj t'' = i} (hφ : φ' ⋙ φ = ψ' ⋙ ψ) :
    restrictDiagram x ht ht' φ h hv ≫ restrictDiagram x ht' ht'' φ' h' hv' =
      restrictDiagram x ht hi ψ g gv ≫ restrictDiagram x hi ht'' ψ' g' gv' :=
  (restrictDiagram_comp x ht ht' ht'' φ h hv φ' h' hv' (φ' ⋙ φ) rfl
      (by rw [Functor.assoc, h, h']) (by rw [Functor.comp_obj, hv', hv])).trans
    (restrictDiagram_comp x ht hi ht'' ψ g gv ψ' g' gv' (φ' ⋙ φ) hφ.symm
      (by rw [Functor.assoc, h, h']) (by rw [Functor.comp_obj, hv', hv])).symm

/-- A composite of restrictions is the restriction along the composite. -/
theorem restrictDiagram_comp_eq {φ : J' ⥤ J} {h : φ ⋙ D = D'} {hv : φ.obj t' = t} {φ' : J'' ⥤ J'}
    {h' : φ' ⋙ D' = D''} {hv' : φ'.obj t'' = t'} {χ : J'' ⥤ J} {hχD : χ ⋙ D = D''}
    {hχv : χ.obj t'' = t} (hχ : φ' ⋙ φ = χ) :
    restrictDiagram x ht ht' φ h hv ≫ restrictDiagram x ht' ht'' φ' h' hv' =
      restrictDiagram x ht ht'' χ hχD hχv :=
  restrictDiagram_comp x ht ht' ht'' φ h hv φ' h' hv' χ hχ hχD hχv

/-- Restriction along the identity. -/
theorem restrictDiagram_id (φ : J ⥤ J) (hφ : φ = 𝟭 J) (h : φ ⋙ D = D) (hv : φ.obj t = t) :
    restrictDiagram x ht ht φ h hv = 𝟙 _ := by
  subst hφ
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (relFibre.restrict_fst _ _ _ _ _ _).trans ?_
  exact (congrArg (pullback.fst _ _ ≫ ·) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _
    fun _ => Subtype.ext (by rfl))).trans ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Restriction between shapes with matching initial objects is a weak equivalence. -/
theorem isWeakEquivalence_restrictDiagram (hF : leftFibrations F.hom) (φ : J' ⥤ J)
    (h : φ ⋙ D = D') (hv : φ.obj t' = t) {a : J'} (ha : IsInitial a)
    (hb : IsInitial (φ.obj a)) :
    HigherCat.IsWeakEquivalence (restrictDiagram x ht ht' φ h hv) :=
  relFibre.isWeakEquivalence_restrict _ x hF _ _ _ _
    (mapOver.isWeakEquivalence_precomp_of_vertex hF (shapeMap φ) (shapeMap_resolvedDiagram φ h)
      (shapeMap_app φ rfl) (leftAnodyne_const_asSmall hb) (leftAnodyne_const_asSmall ha))

/-- The relative fibre of an algebra over `Q`. -/
abbrev arrowSpace {A : CommDGAlgCat.{u} k} (a : A ⟶ Q) : SSet.{u + 1} :=
  diagramSpace x (ComposableArrows.mk₁ a) (t := (1 : Fin 2)) rfl

/-- The side of a simplex at two vertices, as a map of shapes. -/
abbrev side {m : ℕ} (i j : Fin m) (hij : i ≤ j) : Fin 2 ⥤ Fin m :=
  ComposableArrows.mk₁ (homOfLE hij)

variable {A B C : CommDGAlgCat.{u} k} {a : A ⟶ Q} {b : B ⟶ Q} {c : C ⟶ Q}

/-- The first vertex of a simplex is initial. -/
def isInitialZero (m : ℕ) : IsInitial (0 : Fin (m + 1)) :=
  IsInitial.ofUniqueHom (fun y => homOfLE (Fin.zero_le y)) fun _ _ => Subsingleton.elim _ _

/-- The source of a triangle, restricted to its long side. -/
def triangleStart (f : A ⟶ B) (hf : f ≫ b = a) :
    diagramSpace x (ComposableArrows.mk₂ f b) (t := (2 : Fin 3)) rfl ⟶ arrowSpace x a :=
  restrictDiagram x rfl rfl (side 0 2 (by decide))
    (ComposableArrows.ext₁ rfl rfl (by subst hf; simp; rfl)) rfl

/-- The target of a triangle, restricted to its last side. -/
def triangleEnd (f : A ⟶ B) :
    diagramSpace x (ComposableArrows.mk₂ f b) (t := (2 : Fin 3)) rfl ⟶ arrowSpace x b :=
  restrictDiagram x rfl rfl (side 1 2 (by decide))
    (ComposableArrows.ext₁ rfl rfl (by simp; rfl)) rfl

/-- A triangle is determined by its long side. -/
theorem bijective_triangleStart (hF : leftFibrations F.hom) (f : A ⟶ B) (hf : f ≫ b = a) :
    Function.Bijective (SSet.mapπ₀ (triangleStart x f hf)) :=
  (isWeakEquivalence_restrictDiagram x rfl rfl hF _ _ rfl (a := (0 : Fin 2))
    (isInitialZero 1) (isInitialZero 2)).bijective_mapπ₀

/-- The transport of components of relative fibres along a map over `Q`. -/
def relTransport (hF : leftFibrations F.hom) (f : A ⟶ B) (hf : f ≫ b = a) :
    SSet.π₀ (arrowSpace x a) → SSet.π₀ (arrowSpace x b) := fun s =>
  SSet.mapπ₀ (triangleEnd x f) ((Equiv.ofBijective _ (bijective_triangleStart x hF f hf)).symm s)

/-- The transport is read off on any lift. -/
theorem relTransport_eq (hF : leftFibrations F.hom) (f : A ⟶ B) (hf : f ≫ b = a)
    (r : SSet.π₀ (diagramSpace x (ComposableArrows.mk₂ f b) (t := (2 : Fin 3)) rfl)) :
    relTransport x hF f hf (SSet.mapπ₀ (triangleStart x f hf) r) =
      SSet.mapπ₀ (triangleEnd x f) r :=
  congrArg (SSet.mapπ₀ (triangleEnd x f))
    ((Equiv.ofBijective _ (bijective_triangleStart x hF f hf)).symm_apply_apply r)

/-- The side of a tetrahedron at two vertices and the last one. -/
abbrev face {m : ℕ} (i j l : Fin m) (hij : i ≤ j) (hjl : j ≤ l) : Fin 3 ⥤ Fin m :=
  ComposableArrows.mk₂ (homOfLE hij) (homOfLE hjl)

/-- **Transports compose.** -/
theorem relTransport_comp (hF : leftFibrations F.hom) (f : A ⟶ B) (hf : f ≫ b = a) (g : B ⟶ C)
    (hg : g ≫ c = b) (s : SSet.π₀ (arrowSpace x a)) :
    relTransport x hF (f ≫ g) (by rw [Category.assoc, hg, hf]) s =
      relTransport x hF g hg (relTransport x hF f hf s) := by
  let P := ComposableArrows.mk₃ f g c
  let r₀ : diagramSpace x P (t := (3 : Fin 4)) rfl ⟶ arrowSpace x a :=
    restrictDiagram x rfl rfl (side 0 3 (by decide))
      (ComposableArrows.ext₁ rfl rfl (by subst hf hg; simp [P]; rfl)) rfl
  let r₁ : diagramSpace x P (t := (3 : Fin 4)) rfl ⟶
      diagramSpace x (ComposableArrows.mk₂ f b) (t := (2 : Fin 3)) rfl :=
    restrictDiagram x rfl rfl (face 0 1 3 (by decide) (by decide))
      (ComposableArrows.ext₂ rfl rfl rfl (by simp [P]; rfl) (by subst hg; simp [P]; rfl)) rfl
  let r₂ : diagramSpace x P (t := (3 : Fin 4)) rfl ⟶
      diagramSpace x (ComposableArrows.mk₂ g c) (t := (2 : Fin 3)) rfl :=
    restrictDiagram x rfl rfl (face 1 2 3 (by decide) (by decide))
      (ComposableArrows.ext₂ rfl rfl rfl (by simp [P]; rfl) (by simp [P]; rfl)) rfl
  let r₃ : diagramSpace x P (t := (3 : Fin 4)) rfl ⟶
      diagramSpace x (ComposableArrows.mk₂ (f ≫ g) c) (t := (2 : Fin 3)) rfl :=
    restrictDiagram x rfl rfl (face 0 2 3 (by decide) (by decide))
      (ComposableArrows.ext₂ rfl rfl rfl (by simp [P]; rfl) (by simp [P]; rfl)) rfl
  have h₀ : HigherCat.IsWeakEquivalence r₀ :=
    isWeakEquivalence_restrictDiagram x rfl rfl hF _ _ rfl (a := (0 : Fin 2))
      (isInitialZero 1) (isInitialZero 3)
  obtain ⟨q, hq⟩ := h₀.bijective_mapπ₀.2 s
  rw [← hq]
  have e₁ : r₁ ≫ triangleStart x f hf = r₀ := by
    refine restrictDiagram_comp_eq x _ _ _ ?_
    exact ComposableArrows.ext₁ rfl rfl rfl
  have e₃ : r₃ ≫ triangleStart x (f ≫ g) (b := c) (a := a) (by rw [Category.assoc, hg, hf]) =
      r₀ := by
    refine restrictDiagram_comp_eq x _ _ _ ?_
    exact ComposableArrows.ext₁ rfl rfl rfl
  have e₁₂ : r₁ ≫ triangleEnd x f = r₂ ≫ triangleStart x g hg := by
    refine restrictDiagram_square x _ _ _ ?_
    exact ComposableArrows.ext₁ rfl rfl rfl
  have e₂₃ : r₂ ≫ triangleEnd x g = r₃ ≫ triangleEnd x (f ≫ g) (b := c) := by
    refine restrictDiagram_square x _ _ _ ?_
    exact ComposableArrows.ext₁ rfl rfl rfl
  have k₁ := relTransport_eq x hF f hf (SSet.mapπ₀ r₁ q)
  have k₂ := relTransport_eq x hF g hg (SSet.mapπ₀ r₂ q)
  have k₃ := relTransport_eq x hF (f ≫ g) (b := c) (a := a) (by rw [Category.assoc, hg, hf])
    (SSet.mapπ₀ r₃ q)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply] at k₁ k₂ k₃
  rw [e₁] at k₁
  rw [e₃] at k₃
  rw [← e₁₂] at k₂
  rw [k₁, k₂, e₂₃, ← k₃]

/-- **The transport along an identity.** -/
theorem relTransport_id (hF : leftFibrations F.hom) (s : SSet.π₀ (arrowSpace x a)) :
    relTransport x hF (𝟙 A) (Category.id_comp a) s = s := by
  let e : Fin 3 ⥤ Fin 2 := ComposableArrows.mk₂ (𝟙 (0 : Fin 2)) (homOfLE (Fin.zero_le 1))
  let d : arrowSpace x a ⟶ diagramSpace x (ComposableArrows.mk₂ (𝟙 A) a) (t := (2 : Fin 3)) rfl :=
    restrictDiagram x rfl rfl e (ComposableArrows.ext₂ rfl rfl rfl (by simp [e]; rfl)
      (by simp [e]; rfl)) rfl
  have h₀ : d ≫ triangleStart x (𝟙 A) (Category.id_comp a) = 𝟙 _ := by
    refine (restrictDiagram_comp_eq x _ _ _ (χ := 𝟭 _) (hχD := Functor.id_comp _) (hχv := rfl)
      ?_).trans (restrictDiagram_id x _ _ rfl _ _)
    exact ComposableArrows.ext₁ rfl rfl rfl
  have h₁ : d ≫ triangleEnd x (𝟙 A) = 𝟙 _ := by
    refine (restrictDiagram_comp_eq x _ _ _ (χ := 𝟭 _) (hχD := Functor.id_comp _) (hχv := rfl)
      ?_).trans (restrictDiagram_id x _ _ rfl _ _)
    exact ComposableArrows.ext₁ rfl rfl rfl
  have k := relTransport_eq x hF (𝟙 A) (Category.id_comp a) (SSet.mapπ₀ d s)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, h₀, h₁, SSet.mapπ₀_id_apply] at k
  exact k

end DerivedGeometry

end
