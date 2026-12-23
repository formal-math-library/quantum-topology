import Canon.HigherCat.Duals.Witnesses.TensorFamilyArrows

/-!
# Arrows between tuples of finite-dimensional vector spaces

The bar construction of the finite-dimensional vector spaces over a field `K`
(`HigherCat.gammaBar (HigherCat.fdTensorFamilyGamma K)`) has as simplices the tuples of
finite-dimensional vector spaces with their tensor products. This file provides what is needed
to build arrows of its homotopy categories by hand and to compare them: morphisms between the
tuples cut out of one simplex `Ω` are built from linear maps between the factors, given as
relations on the ambient algebra that are graphs of linear maps, and equalities and composites
of the arrows they give are checked on the elements of the factors.

## Main definitions

* `HigherCat.IsLinearGraph`: a relation is the graph of a linear map between two subspaces.
* `HigherCat.TensorFamily.fdAlong`, `HigherCat.TensorFamily.fdArrow`: the tuple of
  finite-dimensional spaces obtained along a map of pointed sets, and the arrow of the
  homotopy category given by a morphism of the underlying tuples.

## Main statements

* `HigherCat.TensorFamily.exists_hom_along₂`: a morphism between two triangles of `Ω` with
  prescribed components at the two factors.
* `HigherCat.TensorFamily.fdArrow_eq_of_maps`,
  `HigherCat.TensorFamily.isComposite_fdArrow_of_maps`: equalities and composites of arrows,
  checked on the elements of the factors.
* `HigherCat.TensorFamily.map_fdArrow`, `HigherCat.TensorFamily.triangleOf_gammaBar_fd`,
  `HigherCat.TensorFamily.edgeOf_gammaBar_fd`: faces, triangles and edges in the bar
  construction.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- A preimage is computed by checking membership point by point; for maps between finite
sets and explicit sets the hypothesis is decidable. -/
theorem preimage_eq_of_forall {α β : Type*} (f : α → β) {S : Set β} {T : Set α}
    (h : ∀ j, f j ∈ S ↔ j ∈ T) : f ⁻¹' S = T :=
  Set.ext h

section Graph

variable {K : Type u} [Field K] {M M' M'' : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup M'] [Module K M'] [AddCommGroup M''] [Module K M'']

/-- A relation `r` between two modules is the graph of a linear map from the submodule `N`
to the submodule `N'`: some linear map `L` from `N` to `N'` has `r x y` exactly when `x` lies
in `N` and `L x = y`. -/
def IsLinearGraph (N : Submodule K M) (N' : Submodule K M') (r : M → M' → Prop) : Prop :=
  ∃ L : N →ₗ[K] N', ∀ x y, r x y ↔ ∃ hx : x ∈ N, (L ⟨x, hx⟩ : M') = y

/-- The graph of a linear map between submodules is a linear graph. -/
theorem isLinearGraph_of_linearMap {N : Submodule K M} {N' : Submodule K M'} (L : N →ₗ[K] N') :
    IsLinearGraph N N' fun x y => ∃ hx : x ∈ N, (L ⟨x, hx⟩ : M') = y :=
  ⟨L, fun _ _ => Iff.rfl⟩

/-- The diagonal of a submodule is the graph of its identity map. -/
theorem isLinearGraph_id (N : Submodule K M) : IsLinearGraph N N fun x y => x ∈ N ∧ x = y :=
  ⟨LinearMap.id, fun _ _ => ⟨fun ⟨hx, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨hx, h⟩⟩⟩

/-- The composite of the graphs of two linear maps is the graph of their composite. -/
theorem IsLinearGraph.comp {N : Submodule K M} {N' : Submodule K M'} {N'' : Submodule K M''}
    {r : M → M' → Prop} {r' : M' → M'' → Prop} (h : IsLinearGraph N N' r)
    (h' : IsLinearGraph N' N'' r') : IsLinearGraph N N'' fun x z => ∃ y, r x y ∧ r' y z := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨L', hL'⟩ := h'
  refine ⟨L' ∘ₗ L, fun x z => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hxy, hyz⟩
    obtain ⟨hx, rfl⟩ := (hL x y).1 hxy
    obtain ⟨hy, rfl⟩ := (hL' _ z).1 hyz
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨_, (hL x _).2 ⟨hx, rfl⟩, (hL' _ _).2 ⟨(L ⟨x, hx⟩).2, rfl⟩⟩

/-- A relation equivalent to the graph of a linear map is the graph of that map. -/
theorem IsLinearGraph.congr {N : Submodule K M} {N' : Submodule K M'} {r r' : M → M' → Prop}
    (h : IsLinearGraph N N' r) (hr : ∀ x y, r' x y ↔ r x y) : IsLinearGraph N N' r' := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun x y => (hr x y).trans (hL x y)⟩

end Graph

namespace TensorFamily

variable {K : Type u} [Field K] {m : ℕ}

/-- The action of a morphism of tuples at a set of labels is the graph of a linear map between
the tensor products. -/
theorem Hom.isLinearGraph {X Y : TensorFamily K m} (f : X ⟶ Y) (S : Set (Fin (m + 1))) :
    IsLinearGraph (X.V S) (Y.V S) (f.Maps S) :=
  ⟨f.app S, fun _ _ => Iff.rfl⟩

/-- A morphism sends zero to zero. -/
theorem Hom.maps_zero {X Y : TensorFamily K m} (f : X ⟶ Y) (S : Set (Fin (m + 1))) :
    f.Maps S 0 0 :=
  ⟨zero_mem _, congrArg Subtype.val (map_zero (f.app S))⟩

/-- A morphism sends a finite sum to the sum of the images. -/
theorem Hom.maps_sum {X Y : TensorFamily K m} (f : X ⟶ Y) (S : Set (Fin (m + 1))) {I : Type*}
    (s : Finset I) (x : I → X.R) (y : I → Y.R) (h : ∀ i ∈ s, f.Maps S (x i) (y i)) :
    f.Maps S (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using f.maps_zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Between two triples of vector spaces with their tensor products there is a morphism with
prescribed components at the two factors, given as graphs of linear maps. -/
theorem exists_hom_maps₂ {X Y : TensorFamily K 2} {r₁ r₂ : X.R → Y.R → Prop}
    (h₁ : IsLinearGraph (X.V {1}) (Y.V {1}) r₁) (h₂ : IsLinearGraph (X.V {2}) (Y.V {2}) r₂) :
    ∃ f : X ⟶ Y, (∀ x y, f.Maps {1} x y ↔ r₁ x y) ∧ ∀ x y, f.Maps {2} x y ↔ r₂ x y := by
  obtain ⟨L₁, hL₁⟩ := h₁
  obtain ⟨L₂, hL₂⟩ := h₂
  obtain ⟨f, hf⟩ := exists_hom_app_atoms (X := X) (Y := Y) (fun β : Fin 2 => {β.succ})
    (fun _ => rfl)
    (Fin.cases (motive := fun β : Fin 2 => X.V {β.succ} →ₗ[K] Y.V {β.succ}) L₁
      (fun i => Fin.cases (motive := fun i : Fin 1 => X.V {i.succ.succ} →ₗ[K] Y.V {i.succ.succ})
        L₂ (fun j => j.elim0) i))
  have h1 : f.app {1} = L₁ := hf 0
  have h2 : f.app {2} = L₂ := hf 1
  refine ⟨f, fun x y => ?_, fun x y => ?_⟩
  · rw [hL₁]
    unfold Hom.Maps
    rw [h1]
  · rw [hL₂]
    unfold Hom.Maps
    rw [h2]

/-- Between two triangles of a tuple `Ω`, the triples obtained along maps `φ` and `φ'` of
pointed sets, there is a morphism with prescribed components at the two factors. The factors
are the tensor products of `Ω` over the fibres `S₁`, `S₂` of `φ` and `S₁'`, `S₂'` of `φ'`, and
the components are given as graphs of linear maps between them. -/
theorem exists_hom_along₂ (Ω : TensorFamily K m)
    (φ φ' : @Quiver.Hom SegalGamma _ (m : ℕ) (2 : ℕ)) {S₁ S₂ S₁' S₂' : Set (Fin (m + 1))}
    (s₁ : φ.hom.toFun ⁻¹' {1} = S₁) (s₂ : φ.hom.toFun ⁻¹' {2} = S₂)
    (s₁' : φ'.hom.toFun ⁻¹' {1} = S₁') (s₂' : φ'.hom.toFun ⁻¹' {2} = S₂')
    {r₁ r₂ : Ω.R → Ω.R → Prop} (h₁ : IsLinearGraph (Ω.V S₁) (Ω.V S₁') r₁)
    (h₂ : IsLinearGraph (Ω.V S₂) (Ω.V S₂') r₂) :
    ∃ f : Ω.along φ ⟶ Ω.along φ', (∀ x y : Ω.R, f.Maps {1} x y ↔ r₁ x y) ∧
      ∀ x y : Ω.R, f.Maps {2} x y ↔ r₂ x y := by
  subst s₁ s₂ s₁' s₂'
  exact exists_hom_maps₂ h₁ h₂


section FiniteDimensional

variable {k : ℕ} (Ω : (finiteDimensional K m).FullSubcategory)

/-- The tuple of finite-dimensional vector spaces obtained from a tuple `Ω` of
finite-dimensional spaces along a map of pointed sets. Its underlying tuple is the one obtained
from the underlying tuple of `Ω`. -/
def fdAlong (φ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)) :
    (finiteDimensional K k).FullSubcategory :=
  ((fdTensorFamilyGamma K).map φ).toFunctor.obj Ω

/-- The arrow of the homotopy category of the classification diagram of tuples of
finite-dimensional vector spaces given by a morphism between the underlying tuples of two
tuples obtained from `Ω`. -/
noncomputable def fdArrow {φ₁ φ₂ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    (f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂) :
    HoArrow (isoNerve (finiteDimensional K k).FullSubcategory) :=
  isoNerveArrow (ObjectProperty.homMk f : fdAlong Ω φ₁ ⟶ fdAlong Ω φ₂)

/-- The arrow of a morphism starts at the point of the tuple obtained along the first map. -/
theorem fdArrow_src {φ₁ φ₂ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    (f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂) :
    (fdArrow Ω f).src = isoNervePoint (fdAlong Ω φ₁) :=
  isoNerveArrow_src _

/-- The arrow of a morphism ends at the point of the tuple obtained along the second map. -/
theorem fdArrow_tgt {φ₁ φ₂ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    (f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂) :
    (fdArrow Ω f).tgt = isoNervePoint (fdAlong Ω φ₂) :=
  isoNerveArrow_tgt _

/-- The identity arrow of the point of a tuple obtained from `Ω` is the arrow of the identity
morphism. -/
theorem fdArrow_id (φ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)) :
    HoArrow.id (isoNervePoint (fdAlong Ω φ)) = fdArrow Ω (𝟙 (Ω.obj.along φ)) :=
  isoNerveArrow_id _

/-- Two morphisms between tuples obtained from `Ω` along equal maps of pointed sets give the
same arrow when the second sends every element of a factor where the first sends it. -/
theorem fdArrow_eq_of_maps {φ₁ φ₂ φ₃ φ₄ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    {f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂} {g : Ω.obj.along φ₃ ⟶ Ω.obj.along φ₄}
    (e₁ : φ₁ = φ₃) (e₂ : φ₂ = φ₄)
    (h : ∀ (β : Fin k) (x y : Ω.obj.R), f.Maps {β.succ} x y → g.Maps {β.succ} x y) :
    fdArrow Ω f = fdArrow Ω g := by
  subst e₁ e₂
  exact congrArg (fdArrow Ω) (Hom.ext_of_maps h)

/-- A morphism between tuples obtained from `Ω` along the same map of pointed sets gives an
identity arrow when it fixes every element of the factors. -/
theorem fdArrow_eq_id_of_maps {φ₁ φ₂ φ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    {f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂} (e₁ : φ₁ = φ) (e₂ : φ₂ = φ)
    (h : ∀ (β : Fin k) (x y : Ω.obj.R), f.Maps {β.succ} x y → x = y) :
    fdArrow Ω f = fdArrow Ω (𝟙 (Ω.obj.along φ)) := by
  subst e₁ e₂
  exact fdArrow_eq_of_maps Ω rfl rfl fun β x y hxy =>
    Hom.maps_id.2 ⟨hxy.mem_left, h β x y hxy⟩

/-- A morphism `w` is the composite of `f` and `g` when on the factors it sends `x` to `z`
whenever `f` sends `x` to `y` and `g` sends `y` to `z`. -/
theorem eq_comp_of_maps {X Y Z : TensorFamily K k} {f : X ⟶ Y} {g : Y ⟶ Z} {w : X ⟶ Z}
    (h : ∀ (β : Fin k) (x : X.R) (y : Y.R) (z : Z.R), f.Maps {β.succ} x y →
      g.Maps {β.succ} y z → w.Maps {β.succ} x z) : w = f ≫ g := by
  refine Hom.ext_of_maps fun β x z hw => ?_
  obtain ⟨y, hy⟩ := f.exists_maps hw.mem_left
  obtain ⟨z', hz'⟩ := g.exists_maps hy.mem_right
  rw [hw.unique (h β x y z' hy hz')]
  exact Hom.maps_comp.2 ⟨y, hy, hz'⟩

/-- The arrow of `w` is a composite of the arrows of `f` and `g`, morphisms between tuples
obtained from `Ω` along maps of pointed sets that match, when on the factors `w` sends `x` to
`z` whenever `f` sends `x` to `y` and `g` sends `y` to `z`. -/
theorem isComposite_fdArrow_of_maps
    {φ₁ φ₂ φ₃ φ₄ φ₅ φ₆ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    {f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂} {g : Ω.obj.along φ₃ ⟶ Ω.obj.along φ₄}
    {w : Ω.obj.along φ₅ ⟶ Ω.obj.along φ₆} (e₁ : φ₂ = φ₃) (e₂ : φ₁ = φ₅) (e₃ : φ₄ = φ₆)
    (h : ∀ (β : Fin k) (x y z : Ω.obj.R), f.Maps {β.succ} x y → g.Maps {β.succ} y z →
      w.Maps {β.succ} x z) :
    HoArrow.IsComposite (fdArrow Ω f) (fdArrow Ω g) (fdArrow Ω w) := by
  subst e₁ e₂ e₃
  have hw : fdArrow Ω w = fdArrow Ω (f ≫ g) := congrArg (fdArrow Ω) (eq_comp_of_maps h)
  rw [hw]
  exact isComposite_isoNerveArrow _ _

/-- The arrows of `f` and `g` compose to an identity arrow when on the factors `g` undoes
`f`. -/
theorem isComposite_fdArrow_id_of_maps
    {φ₁ φ₂ φ₃ φ₄ φ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    {f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂} {g : Ω.obj.along φ₃ ⟶ Ω.obj.along φ₄}
    (e₁ : φ₂ = φ₃) (e₂ : φ₁ = φ) (e₃ : φ₄ = φ)
    (h : ∀ (β : Fin k) (x y z : Ω.obj.R), f.Maps {β.succ} x y → g.Maps {β.succ} y z → x = z) :
    HoArrow.IsComposite (fdArrow Ω f) (fdArrow Ω g) (fdArrow Ω (𝟙 (Ω.obj.along φ))) := by
  subst e₂ e₃
  exact isComposite_fdArrow_of_maps Ω e₁ rfl rfl fun β x y z hxy hyz =>
    Hom.maps_id.2 ⟨hxy.mem_left, h β x y z hxy hyz⟩

/-- Two arrows given by morphisms between tuples obtained from `Ω` along maps of pointed sets
that match have a composite, given by a morphism that acts as the composite relation. -/
theorem exists_isComposite_fdArrow {φ₁ φ₂ φ₃ φ₄ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    (e : φ₂ = φ₃) (f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂) (g : Ω.obj.along φ₃ ⟶ Ω.obj.along φ₄) :
    ∃ w : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₄,
      HoArrow.IsComposite (fdArrow Ω f) (fdArrow Ω g) (fdArrow Ω w) ∧
        ∀ (S : Set (Fin (k + 1))) (x z : Ω.obj.R),
          w.Maps S x z ↔ ∃ y : Ω.obj.R, f.Maps S x y ∧ g.Maps S y z := by
  subst e
  exact ⟨f ≫ g, isComposite_isoNerveArrow _ _, fun S x z => Hom.maps_comp⟩

/-- A simplicial operator of the bar construction of finite-dimensional vector spaces sends
the arrow of a morphism to the arrow of its image along the induced map of pointed sets. -/
theorem map_fdArrow {l : ℕ} {φ₁ φ₂ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)} (θ : ⦋l⦌ ⟶ ⦋k⦌)
    (f : Ω.obj.along φ₁ ⟶ Ω.obj.along φ₂) :
    HoArrow.map ((gammaBar (fdTensorFamilyGamma K)).map θ.op) (fdArrow Ω f) =
      fdArrow Ω (Ω.obj.alongMap (cutHom θ) f) :=
  map_gammaBar_map_isoNerveArrow (fdTensorFamilyGamma K) θ.op
    (ObjectProperty.homMk f : fdAlong Ω φ₁ ⟶ fdAlong Ω φ₂)

/-- The triangle on three vertices of a simplex `Ω` of the bar construction of
finite-dimensional vector spaces is the tuple obtained from `Ω` along the map of pointed sets
induced by the inclusion of the three vertices. -/
theorem triangleOf_gammaBar_fd (a b c : Fin (m + 1)) :
    triangleOf (gammaBar (fdTensorFamilyGamma K)) (isoNervePoint Ω) a b c =
      isoNervePoint (fdAlong Ω (cutHom
        (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left))) :=
  gammaBar_map_app_isoNervePoint (fdTensorFamilyGamma K)
    (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left).op Ω

/-- The edge between two vertices of a simplex `Ω` of the bar construction of
finite-dimensional vector spaces is the tuple obtained from `Ω` along the map of pointed sets
induced by the inclusion of the two vertices. -/
theorem edgeOf_gammaBar_fd (a b : Fin (m + 1)) :
    edgeOf (gammaBar (fdTensorFamilyGamma K)) (isoNervePoint Ω) a b =
      isoNervePoint (fdAlong Ω (cutHom (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left))) :=
  gammaBar_map_app_isoNervePoint (fdTensorFamilyGamma K)
    (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op Ω

end FiniteDimensional

end TensorFamily

end HigherCat
