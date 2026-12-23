import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.HomString
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringReindex

/-!
# Strings of length two and three with given edges

A composable pair with a chosen composite gives a string of length `2` with any vertices and a
tetrahedron one of length `3`; their faces are those of the pairs, on the nose, and morphisms of
such triangles are triples of compatible icons.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2; Lack,
*Icons*.
-/

universe w

noncomputable section

open CategoryTheory Simplicial

namespace Canon.LevelCondition

variable {k : Type w} [Field k] {C : LevelCondition k} {m m' : ℕ} {P Q : Type} [Preorder P]
  [Preorder Q] {L₀ L₁ L₂ L₃ : C.Obj m P} {F : LevelHom L₀.1 L₁.1} {G : LevelHom L₁.1 L₂.1}
  {H : LevelHom L₀.1 L₂.1} {K : LevelHom L₂.1 L₃.1} {J : LevelHom L₁.1 L₃.1}
  {M : LevelHom L₀.1 L₃.1}

/-- The string of length `2` of a pair of morphisms with a composite. -/
def triangleString (τ : F.comp G ≅ H) : C.StringCat m P (Fin 3) :=
  ⟨![L₀, L₁, L₂],
    LevelString.ofTriangle (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ⟩

/-- The string of length `3` of a tetrahedron. -/
def tetrahedronString {τ₃ : F.comp G ≅ H} {τ₁ : H.comp K ≅ M} {τ₂ : F.comp J ≅ M}
    {τ₀ : G.comp K ≅ J}
    (hτ : LevelString.IsTetrahedron
      (W := fun β ↦ ((![L₀, L₁, L₂, L₃] : Fin 4 → C.Obj m P) β).1) τ₃ τ₁ τ₂ τ₀) :
    C.StringCat m P (Fin 4) :=
  ⟨![L₀, L₁, L₂, L₃], LevelString.ofTetrahedron hτ⟩

/-- Restriction in the first two variables commutes with strings of length `2`. -/
theorem restrictStrings_triangleString (τ : F.comp G ≅ H) (φ : ColourMap m' m) (f : Q →o P) :
    (restrictStrings φ f OrderHom.id).obj (triangleString τ) =
      triangleString (L₀ := L₀.pullback φ f) (L₁ := L₁.pullback φ f) (L₂ := L₂.pullback φ f)
        (F := F.pullback φ f) (G := G.pullback φ f) (H := H.pullback φ f)
        (LevelHom.pullbackCompIso φ f τ) := by
  refine Sigma.ext (funext fun β ↦ by fin_cases β <;> rfl) ?_
  refine (heq_of_eq (LevelString.ofTriangle_pullback
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ φ f)).trans ?_
  apply LevelString.heq_ofTriangle
  · exact funext fun β ↦ by fin_cases β <;> rfl
  all_goals exact HEq.rfl

/-- Restriction in the first two variables commutes with strings of length `3`. -/
theorem restrictStrings_tetrahedronString {τ₃ : F.comp G ≅ H} {τ₁ : H.comp K ≅ M}
    {τ₂ : F.comp J ≅ M} {τ₀ : G.comp K ≅ J}
    (hτ : LevelString.IsTetrahedron
      (W := fun β ↦ ((![L₀, L₁, L₂, L₃] : Fin 4 → C.Obj m P) β).1) τ₃ τ₁ τ₂ τ₀)
    (φ : ColourMap m' m) (f : Q →o P) :
    (restrictStrings φ f OrderHom.id).obj (tetrahedronString hτ) =
      tetrahedronString (L₀ := L₀.pullback φ f) (L₁ := L₁.pullback φ f) (L₂ := L₂.pullback φ f)
        (L₃ := L₃.pullback φ f) (F := F.pullback φ f) (G := G.pullback φ f) (H := H.pullback φ f)
        (K := K.pullback φ f) (J := J.pullback φ f) (M := M.pullback φ f)
        (τ₃ := LevelHom.pullbackCompIso φ f τ₃) (τ₁ := LevelHom.pullbackCompIso φ f τ₁)
        (τ₂ := LevelHom.pullbackCompIso φ f τ₂) (τ₀ := LevelHom.pullbackCompIso φ f τ₀)
        (fun S _ _ h X ↦ hτ (φ.toFun S) (f.monotone h) X) := by
  refine Sigma.ext (funext fun β ↦ by fin_cases β <;> rfl) ?_
  refine (heq_of_eq (LevelString.ofTetrahedron_pullback hτ φ f)).trans ?_
  apply LevelString.heq_ofTetrahedron
  · exact funext fun β ↦ by fin_cases β <;> rfl
  all_goals first
    | exact HEq.rfl
    | exact LevelString.IsTetrahedron.pullback hτ φ f

/-- A triangle of identities with identity comparison is the constant string. -/
theorem triangleString_eq_constString {L : C.Obj m P} (h₀ : L₀ = L) (h₁ : L₁ = L) (h₂ : L₂ = L)
    (hF : HEq F (LevelHom.id L.1)) (hG : HEq G (LevelHom.id L.1)) (hH : HEq H (LevelHom.id L.1))
    (τ : F.comp G ≅ H)
    (w : ∀ (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : (L₀.1.collage S).Cell i j h),
      HEq (LevelHom.Icon.cellApp τ.hom S h X) (𝟙 ((((F.comp G).hom S).app i j h).obj X))) :
    triangleString τ = constString (R := Fin 3) L := by
  subst h₀ h₁ h₂
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq hH
  obtain rfl : τ = LevelHom.idCompIso (LevelHom.id _) :=
    Iso.ext (LevelHom.hom_ext_cell fun S i j h X ↦ eq_of_heq ((w S h X).trans HEq.rfl))
  refine Sigma.ext (funext fun β ↦ by fin_cases β <;> rfl) ?_
  change HEq _ (LevelString.const (R := Fin 3) L₂.1)
  rw [LevelString.const_eq_ofTriangle]
  apply LevelString.heq_ofTriangle
  · exact funext fun β ↦ by fin_cases β <;> rfl
  all_goals exact HEq.rfl

/-- A tetrahedron of identities with identity comparisons is the constant string. -/
theorem tetrahedronString_eq_constString {L : C.Obj m P} (h₀ : L₀ = L) (h₁ : L₁ = L)
    (h₂ : L₂ = L) (h₃ : L₃ = L) (hF : HEq F (LevelHom.id L.1)) (hG : HEq G (LevelHom.id L.1))
    (hH : HEq H (LevelHom.id L.1)) (hK : HEq K (LevelHom.id L.1))
    (hJ : HEq J (LevelHom.id L.1)) (hM : HEq M (LevelHom.id L.1))
    {τ₃ : F.comp G ≅ H} {τ₁ : H.comp K ≅ M} {τ₂ : F.comp J ≅ M} {τ₀ : G.comp K ≅ J}
    (hτ : LevelString.IsTetrahedron
      (W := fun β ↦ ((![L₀, L₁, L₂, L₃] : Fin 4 → C.Obj m P) β).1) τ₃ τ₁ τ₂ τ₀)
    (w₃ : ∀ (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : (L₀.1.collage S).Cell i j h),
      HEq (LevelHom.Icon.cellApp τ₃.hom S h X) (𝟙 ((((F.comp G).hom S).app i j h).obj X)))
    (w₁ : ∀ (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : (L₀.1.collage S).Cell i j h),
      HEq (LevelHom.Icon.cellApp τ₁.hom S h X) (𝟙 ((((H.comp K).hom S).app i j h).obj X)))
    (w₂ : ∀ (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : (L₀.1.collage S).Cell i j h),
      HEq (LevelHom.Icon.cellApp τ₂.hom S h X) (𝟙 ((((F.comp J).hom S).app i j h).obj X)))
    (w₀ : ∀ (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : (L₁.1.collage S).Cell i j h),
      HEq (LevelHom.Icon.cellApp τ₀.hom S h X) (𝟙 ((((G.comp K).hom S).app i j h).obj X))) :
    tetrahedronString hτ = constString (R := Fin 4) L := by
  subst h₀ h₁ h₂ h₃
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq hH
  cases eq_of_heq hK
  cases eq_of_heq hJ
  cases eq_of_heq hM
  obtain rfl : τ₃ = LevelHom.idCompIso (LevelHom.id _) :=
    Iso.ext (LevelHom.hom_ext_cell fun S i j h X ↦ eq_of_heq ((w₃ S h X).trans HEq.rfl))
  obtain rfl : τ₁ = LevelHom.idCompIso (LevelHom.id _) :=
    Iso.ext (LevelHom.hom_ext_cell fun S i j h X ↦ eq_of_heq ((w₁ S h X).trans HEq.rfl))
  obtain rfl : τ₂ = LevelHom.idCompIso (LevelHom.id _) :=
    Iso.ext (LevelHom.hom_ext_cell fun S i j h X ↦ eq_of_heq ((w₂ S h X).trans HEq.rfl))
  obtain rfl : τ₀ = LevelHom.idCompIso (LevelHom.id _) :=
    Iso.ext (LevelHom.hom_ext_cell fun S i j h X ↦ eq_of_heq ((w₀ S h X).trans HEq.rfl))
  refine Sigma.ext (funext fun β ↦ by fin_cases β <;> rfl) ?_
  change HEq _ (LevelString.const (R := Fin 4) L₃.1)
  rw [LevelString.const_eq_ofTetrahedron]
  apply LevelString.heq_ofTetrahedron
  · exact funext fun β ↦ by fin_cases β <;> rfl
  all_goals first
    | exact HEq.rfl
    | exact LevelString.isTetrahedron_id _

/-- A triangle whose restriction has identities as edges and comparison restricts to the constant
string. -/
theorem restrictStrings_triangleString_eq_constString (φ : ColourMap m' m) (f : Q →o P)
    {L : C.Obj m' Q} (h₀ : L₀.pullback φ f = L) (h₁ : L₁.pullback φ f = L)
    (h₂ : L₂.pullback φ f = L) (hF : HEq (F.pullback φ f) (LevelHom.id L.1))
    (hG : HEq (G.pullback φ f) (LevelHom.id L.1)) (hH : HEq (H.pullback φ f) (LevelHom.id L.1))
    (τ : F.comp G ≅ H)
    (w : ∀ (S : Fin m' → Bool) {i j : Q} (h : i ≤ j)
      (X : (L₀.1.collage (φ.toFun S)).Cell (f i) (f j) (f.monotone h)),
      HEq (LevelHom.Icon.cellApp τ.hom (φ.toFun S) (f.monotone h) X)
        (𝟙 ((((F.comp G).hom (φ.toFun S)).app (f i) (f j) (f.monotone h)).obj X))) :
    (restrictStrings φ f OrderHom.id).obj (triangleString τ) = constString (R := Fin 3) L :=
  (restrictStrings_triangleString τ φ f).trans
    (triangleString_eq_constString h₀ h₁ h₂ hF hG hH _ fun S _ _ h X ↦ w S h X)

/-- A tetrahedron whose restriction has identities as edges and comparisons restricts to the
constant string. -/
theorem restrictStrings_tetrahedronString_eq_constString (φ : ColourMap m' m) (f : Q →o P)
    {L : C.Obj m' Q} (h₀ : L₀.pullback φ f = L) (h₁ : L₁.pullback φ f = L)
    (h₂ : L₂.pullback φ f = L) (h₃ : L₃.pullback φ f = L)
    (hF : HEq (F.pullback φ f) (LevelHom.id L.1)) (hG : HEq (G.pullback φ f) (LevelHom.id L.1))
    (hH : HEq (H.pullback φ f) (LevelHom.id L.1)) (hK : HEq (K.pullback φ f) (LevelHom.id L.1))
    (hJ : HEq (J.pullback φ f) (LevelHom.id L.1)) (hM : HEq (M.pullback φ f) (LevelHom.id L.1))
    {τ₃ : F.comp G ≅ H} {τ₁ : H.comp K ≅ M} {τ₂ : F.comp J ≅ M} {τ₀ : G.comp K ≅ J}
    (hτ : LevelString.IsTetrahedron
      (W := fun β ↦ ((![L₀, L₁, L₂, L₃] : Fin 4 → C.Obj m P) β).1) τ₃ τ₁ τ₂ τ₀)
    (w₃ : ∀ (S : Fin m' → Bool) {i j : Q} (h : i ≤ j)
      (X : (L₀.1.collage (φ.toFun S)).Cell (f i) (f j) (f.monotone h)),
      HEq (LevelHom.Icon.cellApp τ₃.hom (φ.toFun S) (f.monotone h) X)
        (𝟙 ((((F.comp G).hom (φ.toFun S)).app (f i) (f j) (f.monotone h)).obj X)))
    (w₁ : ∀ (S : Fin m' → Bool) {i j : Q} (h : i ≤ j)
      (X : (L₀.1.collage (φ.toFun S)).Cell (f i) (f j) (f.monotone h)),
      HEq (LevelHom.Icon.cellApp τ₁.hom (φ.toFun S) (f.monotone h) X)
        (𝟙 ((((H.comp K).hom (φ.toFun S)).app (f i) (f j) (f.monotone h)).obj X)))
    (w₂ : ∀ (S : Fin m' → Bool) {i j : Q} (h : i ≤ j)
      (X : (L₀.1.collage (φ.toFun S)).Cell (f i) (f j) (f.monotone h)),
      HEq (LevelHom.Icon.cellApp τ₂.hom (φ.toFun S) (f.monotone h) X)
        (𝟙 ((((F.comp J).hom (φ.toFun S)).app (f i) (f j) (f.monotone h)).obj X)))
    (w₀ : ∀ (S : Fin m' → Bool) {i j : Q} (h : i ≤ j)
      (X : (L₁.1.collage (φ.toFun S)).Cell (f i) (f j) (f.monotone h)),
      HEq (LevelHom.Icon.cellApp τ₀.hom (φ.toFun S) (f.monotone h) X)
        (𝟙 ((((G.comp K).hom (φ.toFun S)).app (f i) (f j) (f.monotone h)).obj X))) :
    (restrictStrings φ f OrderHom.id).obj (tetrahedronString hτ) = constString (R := Fin 4) L :=
  (restrictStrings_tetrahedronString hτ φ f).trans
    (tetrahedronString_eq_constString h₀ h₁ h₂ h₃ hF hG hH hK hJ hM _
      (fun S _ _ h X ↦ w₃ S h X) (fun S _ _ h X ↦ w₁ S h X) (fun S _ _ h X ↦ w₂ S h X)
      fun S _ _ h X ↦ w₀ S h X)

private theorem δ_two_eq :
    ((SimplexCategory.δ (2 : Fin 3)).toOrderHom : Fin 2 →o Fin 3) =
      LevelString.succMap (OrderHom.const (Fin 1) (0 : Fin 2)) :=
  OrderHom.ext _ _ (funext fun β ↦ by fin_cases β <;> rfl)

private theorem δ_one_eq :
    ((SimplexCategory.δ (1 : Fin 3)).toOrderHom : Fin 2 →o Fin 3) =
      LevelString.succMap (Fin.succOrderEmb 1).toOrderHom :=
  OrderHom.ext _ _ (funext fun β ↦ by fin_cases β <;> rfl)

private theorem δ_zero_eq (n : ℕ) :
    ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom : Fin (n + 1) →o Fin (n + 2)) =
      (Fin.succOrderEmb (n + 1)).toOrderHom :=
  OrderHom.ext _ _ (funext fun β ↦ congrFun Fin.succAbove_zero β)

/-- The face of a string of length `2` opposite to its last vertex. -/
theorem triangleString_face_two (τ : F.comp G ≅ H) :
    (restrictStrings (ColourMap.id m) OrderHom.id
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).obj (triangleString τ) =
        (homString L₀ L₁).obj F := by
  rw [restrictStrings_id_eq_reindexStrings, δ_two_eq]
  exact Sigma.ext (funext fun β ↦ by fin_cases β <;> rfl)
    ((LevelString.reindex_front_ofTriangle
      (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ).trans
        (LevelString.heq_ofHom (funext fun β ↦ by fin_cases β <;> rfl) HEq.rfl))

/-- The face of a string of length `2` opposite to its middle vertex. -/
theorem triangleString_face_one (τ : F.comp G ≅ H) :
    (restrictStrings (ColourMap.id m) OrderHom.id
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).obj (triangleString τ) =
        (homString L₀ L₂).obj H := by
  rw [restrictStrings_id_eq_reindexStrings, δ_one_eq]
  exact Sigma.ext (funext fun β ↦ by fin_cases β <;> rfl)
    ((LevelString.reindex_middle_ofTriangle
      (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ).trans
        (LevelString.heq_ofHom (funext fun β ↦ by fin_cases β <;> rfl) HEq.rfl))

/-- The face of a string of length `2` opposite to its first vertex. -/
theorem triangleString_face_zero (τ : F.comp G ≅ H) :
    (restrictStrings (ColourMap.id m) OrderHom.id
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).obj (triangleString τ) =
        (homString L₁ L₂).obj G := by
  rw [restrictStrings_id_eq_reindexStrings, δ_zero_eq 1]
  exact Sigma.ext (funext fun β ↦ by fin_cases β <;> rfl)
    ((heq_of_eq (LevelString.reindex_succ_ofTriangle
      (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ)).trans
        (LevelString.heq_ofHom (funext fun β ↦ by fin_cases β <;> rfl) HEq.rfl))

private theorem δ_three_eq :
    ((SimplexCategory.δ (3 : Fin 4)).toOrderHom : Fin 3 →o Fin 4) =
      LevelString.succMap (LevelString.succMap (OrderHom.const (Fin 1) (0 : Fin 2))) :=
  OrderHom.ext _ _ (funext fun β ↦ by fin_cases β <;> rfl)

private theorem δ_two_eq' :
    ((SimplexCategory.δ (2 : Fin 4)).toOrderHom : Fin 3 →o Fin 4) =
      LevelString.succMap (LevelString.succMap (Fin.succOrderEmb 1).toOrderHom) :=
  OrderHom.ext _ _ (funext fun β ↦ by fin_cases β <;> rfl)

private theorem δ_one_eq' :
    ((SimplexCategory.δ (1 : Fin 4)).toOrderHom : Fin 3 →o Fin 4) =
      LevelString.succMap (Fin.succOrderEmb 2).toOrderHom :=
  OrderHom.ext _ _ (funext fun β ↦ by fin_cases β <;> rfl)

/-- The faces of a string of length `3`. -/
theorem tetrahedronString_faces {τ₃ : F.comp G ≅ H} {τ₁ : H.comp K ≅ M} {τ₂ : F.comp J ≅ M}
    {τ₀ : G.comp K ≅ J}
    (hτ : LevelString.IsTetrahedron
      (W := fun β ↦ ((![L₀, L₁, L₂, L₃] : Fin 4 → C.Obj m P) β).1) τ₃ τ₁ τ₂ τ₀) :
    (restrictStrings (ColourMap.id m) OrderHom.id
        ((SimplexCategory.δ (3 : Fin 4)).toOrderHom : Fin 3 →o Fin 4)).obj (tetrahedronString hτ) =
          triangleString τ₃ ∧
      (restrictStrings (ColourMap.id m) OrderHom.id
        ((SimplexCategory.δ (0 : Fin 4)).toOrderHom : Fin 3 →o Fin 4)).obj (tetrahedronString hτ) =
          triangleString τ₀ ∧
      (restrictStrings (ColourMap.id m) OrderHom.id
        ((SimplexCategory.δ (2 : Fin 4)).toOrderHom : Fin 3 →o Fin 4)).obj (tetrahedronString hτ) =
          triangleString τ₂ ∧
      (restrictStrings (ColourMap.id m) OrderHom.id
        ((SimplexCategory.δ (1 : Fin 4)).toOrderHom : Fin 3 →o Fin 4)).obj (tetrahedronString hτ) =
          triangleString τ₁ := by
  simp only [restrictStrings_id_eq_reindexStrings, δ_three_eq, δ_two_eq', δ_one_eq', δ_zero_eq 2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Sigma.ext (funext fun β ↦ by
    fin_cases β <;> rfl) ((LevelString.reindex_front_ofTetrahedron hτ).trans ?_)
    apply LevelString.heq_ofTriangle
    · exact funext fun β ↦ by fin_cases β <;> rfl
    all_goals exact HEq.rfl
  · refine Sigma.ext (funext fun β ↦ by
    fin_cases β <;> rfl) ((heq_of_eq (LevelString.reindex_succ_ofTetrahedron hτ)).trans ?_)
    apply LevelString.heq_ofTriangle
    · exact funext fun β ↦ by fin_cases β <;> rfl
    all_goals exact HEq.rfl
  · refine Sigma.ext (funext fun β ↦ by
    fin_cases β <;> rfl) ((LevelString.reindex_two_ofTetrahedron hτ).trans ?_)
    apply LevelString.heq_ofTriangle
    · exact funext fun β ↦ by fin_cases β <;> rfl
    all_goals exact HEq.rfl
  · refine Sigma.ext (funext fun β ↦ by
    fin_cases β <;> rfl) ((LevelString.reindex_one_ofTetrahedron hτ).trans ?_)
    apply LevelString.heq_ofTriangle
    · exact funext fun β ↦ by fin_cases β <;> rfl
    all_goals exact HEq.rfl

variable {F' : LevelHom L₀.1 L₁.1} {G' : LevelHom L₁.1 L₂.1} {H' : LevelHom L₀.1 L₂.1}
  {τ : F.comp G ≅ H} {τ' : F'.comp G' ≅ H'} (η : F ⟶ F') (θ : G ⟶ G') (ζ : H ⟶ H')
  (w : τ.hom ≫ ζ = LevelHom.hcomp η θ ≫ τ'.hom)

/-- The morphism of strings of length `2` of three compatible icons. -/
def triangleStringMap : triangleString τ ⟶ triangleString τ' :=
  (C.stringIncl _).map
    (LevelString.ofTriangleMap (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) η θ ζ w)

/-- The face opposite to the last vertex of a morphism of strings of length `2`. -/
theorem triangleStringMap_face_two :
    HEq ((restrictStrings (ColourMap.id m) OrderHom.id
        ((SimplexCategory.δ (2 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).map
          (triangleStringMap η θ ζ w)) ((homString L₀ L₁).map η) := by
  rw [restrictStrings_id_eq_reindexStrings, δ_two_eq]
  have hW : (fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P)
      (LevelString.succMap (OrderHom.const (Fin 1) (0 : Fin 2)) β)).1) =
      fun β ↦ ((![L₀, L₁] : Fin 2 → C.Obj m P) β).1 :=
    funext fun β ↦ by fin_cases β <;> rfl
  have hx := ((LevelString.reindex_front_ofTriangle
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ)).trans
      (LevelString.heq_ofHom hW HEq.rfl)
  have hy := ((LevelString.reindex_front_ofTriangle
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ')).trans
      (LevelString.heq_ofHom hW HEq.rfl)
  refine heq_stringIncl_map_congr (funext fun β ↦ by fin_cases β <;> rfl) hx hy ?_
  refine LevelString.heq_of_app hW hx hy fun {β γ} h ↦ ?_
  fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;> exact HEq.rfl

/-- The face opposite to the first vertex of a morphism of strings of length `2`. -/
theorem triangleStringMap_face_zero :
    HEq ((restrictStrings (ColourMap.id m) OrderHom.id
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).map
          (triangleStringMap η θ ζ w)) ((homString L₁ L₂).map θ) := by
  rw [restrictStrings_id_eq_reindexStrings, δ_zero_eq 1]
  have hW : (fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) ((Fin.succOrderEmb 2).toOrderHom β)).1) =
      fun β ↦ ((![L₁, L₂] : Fin 2 → C.Obj m P) β).1 :=
    funext fun β ↦ by fin_cases β <;> rfl
  have hx := (heq_of_eq (LevelString.reindex_succ_ofTriangle
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ)).trans
      (LevelString.heq_ofHom hW HEq.rfl)
  have hy := (heq_of_eq (LevelString.reindex_succ_ofTriangle
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ')).trans
      (LevelString.heq_ofHom hW HEq.rfl)
  refine heq_stringIncl_map_congr (funext fun β ↦ by fin_cases β <;> rfl) hx hy ?_
  refine LevelString.heq_of_app hW hx hy fun {β γ} h ↦ ?_
  fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;> exact HEq.rfl

/-- The face opposite to the middle vertex of a morphism of strings of length `2`. -/
theorem triangleStringMap_face_one :
    HEq ((restrictStrings (ColourMap.id m) OrderHom.id
        ((SimplexCategory.δ (1 : Fin 3)).toOrderHom : Fin 2 →o Fin 3)).map
          (triangleStringMap η θ ζ w)) ((homString L₀ L₂).map ζ) := by
  rw [restrictStrings_id_eq_reindexStrings, δ_one_eq]
  have hW : (fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P)
      (LevelString.succMap (Fin.succOrderEmb 1).toOrderHom β)).1) =
      fun β ↦ ((![L₀, L₂] : Fin 2 → C.Obj m P) β).1 :=
    funext fun β ↦ by fin_cases β <;> rfl
  have hx := ((LevelString.reindex_middle_ofTriangle
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ)).trans
      (LevelString.heq_ofHom hW HEq.rfl)
  have hy := ((LevelString.reindex_middle_ofTriangle
    (W := fun β ↦ ((![L₀, L₁, L₂] : Fin 3 → C.Obj m P) β).1) τ')).trans
      (LevelString.heq_ofHom hW HEq.rfl)
  refine heq_stringIncl_map_congr (funext fun β ↦ by fin_cases β <;> rfl) hx hy ?_
  refine LevelString.heq_of_app hW hx hy fun {β γ} h ↦ ?_
  fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;> exact HEq.rfl

end Canon.LevelCondition

end
