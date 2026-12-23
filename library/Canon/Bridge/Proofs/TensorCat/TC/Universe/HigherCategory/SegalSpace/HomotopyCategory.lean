import Canon.Bridge.Proofs.TensorCat.TC.Universe.SegalSpace.Composition
import Canon.Bridge.Proofs.TensorCat.TC.Universe.SegalSpace.FibreRestriction

/-!
# The homotopy category of a Segal space

Its objects are the vertices of the space of objects, its morphisms the components of the spaces
of morphisms. Composition inverts the bijection given by the Segal condition on components and
takes the long edge.

A prime marks the version in every universe of a notion of universe `0`.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace Canon

namespace SimplicialSpace

variable {X Y Z : SimplicialSpace.{w}} (hX : X.IsSegalSpace)

/-- The set of morphisms from `x` to `y` of the homotopy category: the components of the homotopy
fibre of source and target over `(x, y)`. -/
abbrev HomClass' (x y : (X _⦋0⦌) _⦋0⦌) : Type w :=
  SSet.π₀ (X.vertexFibre' (a := ⦋1⦌) ![x, y])

namespace HomClass'

/-- The class of the degenerate edge at an object. -/
noncomputable def id (x : (X _⦋0⦌) _⦋0⦌) : HomClass' x x :=
  SSet.mapπ₀ (vertexFibre'.reindex (x := ![x]) (SimplexCategory.σ (0 : Fin 1))
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    (SSet.π₀.mk (vertexFibre'.ofSimplex (b := ⦋0⦌) x fun i ↦ by
      obtain rfl : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      have : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ := Subsingleton.elim _ _
      rw [this, op_id, X.map_id]
      rfl))

/-- Composition: the long edge of a triangle whose short edges are the given classes. By the
Segal condition the components of triangles over three objects are the pairs of classes. -/
noncomputable def comp {x y z : (X _⦋0⦌) _⦋0⦌} (f : HomClass' x y) (g : HomClass' y z) :
    HomClass' x z :=
  SSet.mapπ₀ (vertexFibre'.reindex (x := ![x, y, z]) (SimplexCategory.δ (1 : Fin 3))
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    ((Equiv.ofBijective _ (vertexFibre'.splitting_bijective (m := 1) (l := 1) (x := ![x, y, z])
      (xf := ![x, y]) (xb := ![y, z]) hX (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))).symm (f, g))

variable {x y z w : (X _⦋0⦌) _⦋0⦌}

/-- The long edge of any triangle is the composite of its short edges. -/
theorem comp_triangle {b : SimplexCategory} {t : Fin (b.len + 1) → (X _⦋0⦌) _⦋0⦌}
    (d : SSet.π₀ (X.vertexFibre' t)) (τ : ⦋2⦌ ⟶ b) {e₀ e₁ e₂ : ⦋1⦌ ⟶ b}
    (h₂ : SimplexCategory.δ 2 ≫ τ = e₂) (h₀ : SimplexCategory.δ 0 ≫ τ = e₀)
    (h₁ : SimplexCategory.δ 1 ≫ τ = e₁) (k₂ : ∀ i, ![x, y] i = t (e₂.toOrderHom i))
    (k₀ : ∀ i, ![y, z] i = t (e₀.toOrderHom i)) (k₁ : ∀ i, ![x, z] i = t (e₁.toOrderHom i)) :
    comp hX (SSet.mapπ₀ (vertexFibre'.reindex e₂ k₂) d)
        (SSet.mapπ₀ (vertexFibre'.reindex e₀ k₀) d) =
      SSet.mapπ₀ (vertexFibre'.reindex e₁ k₁) d := by
  subst h₀ h₁ h₂
  have hτ : ∀ i : Fin 3, ![x, y, z] i = t (τ.toOrderHom i) := fun i ↦ by
    fin_cases i
    · exact k₂ 0
    · exact k₂ 1
    · exact k₀ 1
  let u := SSet.mapπ₀ (vertexFibre'.reindex τ hτ) d
  have hu : (Equiv.ofBijective _ (vertexFibre'.splitting_bijective (m := 1) (l := 1)
      (x := ![x, y, z]) (xf := ![x, y]) (xb := ![y, z]) hX (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))).symm
      (SSet.mapπ₀ (vertexFibre'.reindex (SimplexCategory.δ 2 ≫ τ) k₂) d,
        SSet.mapπ₀ (vertexFibre'.reindex (SimplexCategory.δ 0 ≫ τ) k₀) d) = u := by
    rw [Equiv.symm_apply_eq]
    refine (Prod.ext ?_ ?_).symm
    · exact vertexFibre'.restrict_restrict τ _ hτ _
        (congrArg (· ≫ τ) (by ext i; fin_cases i <;> rfl)) d
    · exact vertexFibre'.restrict_restrict τ _ hτ _
        (congrArg (· ≫ τ) (by ext i; fin_cases i <;> rfl)) d
  rw [comp, hu]
  exact vertexFibre'.restrict_restrict τ _ hτ _ rfl d

include hX in
theorem id_comp (f : HomClass' x y) : comp hX (id x) f = f := by
  have := hX.isKan
  have h₀ : ∀ i, ![x] i = ![x, y] ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom i) := fun i ↦ by
    fin_cases i; rfl
  have hid : id x = SSet.mapπ₀ (vertexFibre'.reindex (x := ![x, y]) (x' := ![x, x])
      (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) f := by
    refine Eq.trans ?_ (vertexFibre'.restrict_restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (SimplexCategory.σ (0 : Fin 1)) h₀ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) rfl f)
    exact congrArg _ ((vertexFibre'.subsingleton_π₀ ![x]).elim _ _)
  refine (congrArg₂ (comp hX) hid
    (vertexFibre'.restrict_id (fun _ ↦ rfl) f).symm).trans ?_
  refine (comp_triangle hX f (SimplexCategory.σ (0 : Fin 2))
    (e₂ := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (e₁ := 𝟙 _) (by ext i; fin_cases i <;> rfl) _ _ (fun _ ↦ rfl)).trans ?_
  exact vertexFibre'.restrict_id (fun _ ↦ rfl) f

include hX in
theorem comp_id (f : HomClass' x y) : comp hX f (id y) = f := by
  have := hX.isKan
  have h₀ : ∀ i, ![y] i = ![x, y] ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom i) := fun i ↦ by
    fin_cases i; rfl
  have hid : id y = SSet.mapπ₀ (vertexFibre'.reindex (x := ![x, y]) (x' := ![y, y])
      (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) f := by
    refine Eq.trans ?_ (vertexFibre'.restrict_restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (SimplexCategory.σ (0 : Fin 1)) h₀ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) rfl f)
    exact congrArg _ ((vertexFibre'.subsingleton_π₀ ![y]).elim _ _)
  refine (congrArg₂ (comp hX)
    (vertexFibre'.restrict_id (fun _ ↦ rfl) f).symm hid).trans ?_
  refine (comp_triangle hX f (SimplexCategory.σ (1 : Fin 2))
    (by ext i; fin_cases i <;> rfl)
    (e₀ := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (by ext i; fin_cases i <;> rfl)
    (e₁ := 𝟙 _) (by ext i; fin_cases i <;> rfl) _ _ (fun _ ↦ rfl)).trans ?_
  exact vertexFibre'.restrict_id (fun _ ↦ rfl) f

theorem assoc (f : HomClass' x y) (g : HomClass' y z) (h : HomClass' z w) :
    comp hX (comp hX f g) h = comp hX f (comp hX g h) := by
  obtain ⟨u, hu⟩ := (vertexFibre'.splitting_bijective (m := 1) (l := 1) (x := ![x, y, z])
      (xf := ![x, y]) (xb := ![y, z]) hX (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)).2 (f, g)
  have hf₀ : ∀ i, ![x, y, z] i = ![x, y, z, w] ((frontIncl 2 1).toOrderHom i) := fun i ↦ by
    fin_cases i <;> rfl
  obtain ⟨v, hv⟩ := (vertexFibre'.splitting_bijective (m := 2) (l := 1) (x := ![x, y, z, w])
      (xf := ![x, y, z]) (xb := ![z, w]) hX hf₀ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)).2 (u, h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
  simp only [vertexFibre'.restrict_restrict _ _ _ _ rfl]
  let e02 := SimplexCategory.δ (1 : Fin 3) ≫ frontIncl 2 1
  let e13 := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)
  let e03 := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4)
  have k₁₃ : ∀ i, ![y, w] i = ![x, y, z, w] (e13.toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have k₀₂ : ∀ i, ![x, z] i = ![x, y, z, w] (e02.toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have k₀₃ : ∀ i, ![x, w] i = ![x, y, z, w] (e03.toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  rw [comp_triangle hX v (frontIncl 2 1) (e₂ := frontIncl 1 1 ≫ frontIncl 2 1)
      (e₀ := backIncl 1 1 ≫ frontIncl 2 1) (e₁ := e02)
      (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl _ _ k₀₂,
    comp_triangle hX v (SimplexCategory.δ (1 : Fin 4)) (e₂ := e02) (e₀ := backIncl 2 1)
      (e₁ := e03) (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl _ _ k₀₃,
    comp_triangle hX v (SimplexCategory.δ (0 : Fin 4)) (e₂ := backIncl 1 1 ≫ frontIncl 2 1)
      (e₀ := backIncl 2 1) (e₁ := e13)
      (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl _ _ k₁₃,
    comp_triangle hX v (SimplexCategory.δ (2 : Fin 4)) (e₂ := frontIncl 1 1 ≫ frontIncl 2 1)
      (e₀ := e13) (e₁ := e03) (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
      (by ext i; fin_cases i <;> rfl) _ _ k₀₃]

end HomClass'

/-- The objects of the homotopy category of a Segal space: the vertices of the space of
objects. -/
structure HomotopyCategory' (X : SimplicialSpace.{w}) (hX : X.IsSegalSpace) : Type w where
  /-- The object, a vertex of the space of objects. -/
  pt : (X _⦋0⦌) _⦋0⦌

/-- The homotopy category `h₁(X)` of a Segal space: its objects are the vertices of the space of
objects, its morphisms from `x` to `y` the path components of the space of morphisms
`{x} ×ʰ X₁ ×ʰ {y}`, composed by inverting the Segal bijection on components and taking the long
edge.

-/
noncomputable instance HomotopyCategory'.category : Category.{w} (HomotopyCategory' X hX) where
  Hom a b := HomClass' a.pt b.pt
  id a := HomClass'.id a.pt
  comp f g := HomClass'.comp hX f g
  id_comp f := HomClass'.id_comp hX f
  comp_id f := HomClass'.comp_id hX f
  assoc f g h := HomClass'.assoc hX f g h

namespace HomotopyCategory'

variable {hX} {hY : Y.IsSegalSpace} {hZ : Z.IsSegalSpace}

/-- The map of classes of morphisms induced by a map of simplicial spaces. -/
noncomputable def mapHom (F : X ⟶ Y) (x y : (X _⦋0⦌) _⦋0⦌) (f : HomClass' x y) :
    HomClass' ((F.app (op ⦋0⦌)).app _ x) ((F.app (op ⦋0⦌)).app _ y) :=
  SSet.mapπ₀ (vertexFibre'.map F (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) f

theorem mapHom_restrict (F : X ⟶ Y) {x y : (X _⦋0⦌) _⦋0⦌} {b : SimplexCategory}
    {t : Fin (b.len + 1) → (X _⦋0⦌) _⦋0⦌} {t' : Fin (b.len + 1) → (Y _⦋0⦌) _⦋0⦌}
    (ht : ∀ i, t' i = (F.app (op ⦋0⦌)).app _ (t i)) (θ : ⦋1⦌ ⟶ b)
    (h : ∀ i, ![x, y] i = t (θ.toOrderHom i))
    (h' : ∀ i, ![(F.app (op ⦋0⦌)).app _ x, (F.app (op ⦋0⦌)).app _ y] i = t' (θ.toOrderHom i))
    (d : SSet.π₀ (X.vertexFibre' t)) :
    mapHom F x y (SSet.mapπ₀ (vertexFibre'.reindex θ h) d) =
      SSet.mapπ₀ (vertexFibre'.reindex θ h') (SSet.mapπ₀ (vertexFibre'.map F ht) d) := by
  rw [mapHom, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply,
    vertexFibre'.reindex_map F θ h _ ht]

theorem mapHom_id (hY : Y.IsSegalSpace) (F : X ⟶ Y) (x : (X _⦋0⦌) _⦋0⦌) :
    mapHom F x x (HomClass'.id x) = HomClass'.id ((F.app (op ⦋0⦌)).app _ x) := by
  have := hY.isKan
  refine (mapHom_restrict F (t := ![x]) (t' := ![(F.app (op ⦋0⦌)).app _ x])
    (fun i ↦ by fin_cases i; rfl) _ _ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) _).trans ?_
  exact congrArg _ ((vertexFibre'.subsingleton_π₀ ![(F.app (op ⦋0⦌)).app _ x]).elim _ _)

theorem mapHom_comp (hX : X.IsSegalSpace) (hY : Y.IsSegalSpace) (F : X ⟶ Y)
    {x y z : (X _⦋0⦌) _⦋0⦌} (f : HomClass' x y) (g : HomClass' y z) :
    mapHom F x z (HomClass'.comp hX f g) =
      HomClass'.comp hY (mapHom F x y f) (mapHom F y z g) := by
  let s₂ : ∀ i, ![x, y] i = ![x, y, z] ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  let s₀ : ∀ i, ![y, z] i = ![x, y, z] ((SimplexCategory.δ (0 : Fin 3)).toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  let s₁ : ∀ i, ![x, z] i = ![x, y, z] ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) :=
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  obtain ⟨u, hu⟩ := (vertexFibre'.splitting_bijective (m := 1) (l := 1) (x := ![x, y, z])
      (xf := ![x, y]) (xb := ![y, z]) hX (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)).2 (f, g)
  obtain ⟨hf, hg⟩ := Prod.mk.inj hu
  have hf' : SSet.mapπ₀ (vertexFibre'.reindex (SimplexCategory.δ (2 : Fin 3)) s₂) u = f :=
    (vertexFibre'.restrict_congr (by ext i; fin_cases i <;> rfl) _ _ u).trans hf
  have hg' : SSet.mapπ₀ (vertexFibre'.reindex (SimplexCategory.δ (0 : Fin 3)) s₀) u = g :=
    (vertexFibre'.restrict_congr (by ext i; fin_cases i <;> rfl) _ _ u).trans hg
  rw [← hf', ← hg', HomClass'.comp_triangle hX u (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) s₂ s₀ s₁]
  have ht : ∀ i, ![(F.app (op ⦋0⦌)).app _ x, (F.app (op ⦋0⦌)).app _ y,
      (F.app (op ⦋0⦌)).app _ z] i = (F.app (op ⦋0⦌)).app _ (![x, y, z] i) := fun i ↦ by
    fin_cases i <;> rfl
  rw [mapHom_restrict F ht _ s₁ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
    mapHom_restrict F ht _ s₂ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
    mapHom_restrict F ht _ s₀ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
    HomClass'.comp_triangle hY _ (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _)]

/-- The functor of homotopy categories induced by a map of Segal spaces. -/
noncomputable def map (F : X ⟶ Y) : HomotopyCategory' X hX ⥤ HomotopyCategory' Y hY where
  obj a := { pt := (F.app (op ⦋0⦌)).app _ a.pt }
  map f := mapHom F _ _ f
  map_id a := mapHom_id hY F a.pt
  map_comp _ _ := mapHom_comp hX hY F _ _

theorem map_id : map (hY := hX) (𝟙 X) = 𝟭 (HomotopyCategory' X hX) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ by
    obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective f
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem map_comp (F : X ⟶ Y) (G : Y ⟶ Z) :
    map (hX := hX) (hY := hZ) (F ≫ G) = map (hY := hY) F ⋙ map G :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ by
    obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective f
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end HomotopyCategory'

end SimplicialSpace

end Canon
