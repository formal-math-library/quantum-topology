/-
Invertible arrows of Segal spaces, by homotopy pullbacks.
-/
import Canon.HigherCat.Duals.Witnesses.PicardConverse
import Canon.HigherCat.DwyerKan.Witnesses.FullyFaithfulComplete
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherCat.InvertibleTriangle
import Canon.Lemmas.TangleGeneral.BaseChangeFibres

/-!
# The space of invertible arrows

Calaque and Scheimbauer define the space of invertible arrows of a Segal space `X` as a homotopy
pullback of `X₁` over its path components, along the maps from the walking isomorphism to `X`; by
their Lemma 1.14 these maps form the space of tetrahedra of `X` whose edges `02` and `13` are
contracted to points.  Here this space is shown to be the simplicial subset `invSpace X` of `X₁`,
and completeness to be a homotopy pullback condition.

The proof compares cones: along an invertible arrow `e` from `x` to `y` the cones over `e` are both
the arrows out of `x` and the arrows out of `y`.

## Main statements

* `Checks.InvertibleArrows.isCartesianAt_start`: precomposition with an invertible arrow.
* `Checks.InvertibleArrows.isWeakEquivalence_edge`: the tetrahedra with contracted edges are, by
  their edge `01`, the space of invertible arrows.
* `Checks.InvertibleArrows.exists_isHomotopyPullback_invSpace`: the definition of the source.
* `Checks.InvertibleArrows.isCompleteSegalSpace_iff`: complete Segal spaces.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HomotopicalAlgebra SSet.modelCategoryQuillen Limits

noncomputable section

namespace Checks.InvertibleArrows

/-- **Two out of six.** -/
theorem twoOutOfSix {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D}
    (h₁ : IsWeakEquivalence (f ≫ g)) (h₂ : IsWeakEquivalence (g ≫ h)) : IsWeakEquivalence h := by
  refine IsWeakEquivalence.of_comp_left (f := g) (fun W _ => ?_) h₂
  have k₁ := h₁ W
  have k₂ := h₂ W
  rw [HomotopyClass.precomp_comp] at k₁ k₂
  exact ⟨k₁.1.of_comp, k₂.2.of_comp⟩

section

variable {X Y : SimplicialObject SSet.{u}} (p : Y ⟶ X) {a b c : SimplexCategoryᵒᵖ}

/-- The map of homotopy fibres of a map of simplicial spaces along an operator. -/
abbrev fibreMap (θ : a ⟶ b) {s : Δ[0] ⟶ X.obj a} {t : Δ[0] ⟶ X.obj b}
    (h : s ≫ X.map θ = 𝟙 _ ≫ t) : hoPullback (p.app a) s ⟶ hoPullback (p.app b) t :=
  hoPullback.map (Y.map θ) (𝟙 _) (X.map θ) (p.naturality θ).symm h

/-- The map of homotopy fibres along an operator at a point is a weak equivalence. -/
def IsCartesianAt (θ : a ⟶ b) (s : Δ[0] ⟶ X.obj a) : Prop :=
  IsWeakEquivalence (fibreMap p θ (s := s) (t := s ≫ X.map θ) (by simp))

variable {p}

/-- The image of the point may be given a name. -/
theorem isCartesianAt_iff {θ : a ⟶ b} {s : Δ[0] ⟶ X.obj a} {t : Δ[0] ⟶ X.obj b}
    (h : s ≫ X.map θ = 𝟙 _ ≫ t) : IsCartesianAt p θ s ↔ IsWeakEquivalence (fibreMap p θ h) := by
  obtain rfl : t = s ≫ X.map θ := by simpa using h.symm
  rfl

/-- The maps of homotopy fibres compose. -/
theorem fibreMap_comp (θ : a ⟶ b) (φ : b ⟶ c) {s : Δ[0] ⟶ X.obj a} {t : Δ[0] ⟶ X.obj b}
    {r : Δ[0] ⟶ X.obj c} (h : s ≫ X.map θ = 𝟙 _ ≫ t) (h' : t ≫ X.map φ = 𝟙 _ ≫ r)
    (h'' : s ≫ X.map (θ ≫ φ) = 𝟙 _ ≫ r) :
    fibreMap p θ h ≫ fibreMap p φ h' = fibreMap p (θ ≫ φ) h'' :=
  hoPullback.hom_ext (by simp) (by simp) (by simp)

/-- The identity operator. -/
theorem IsCartesianAt.id (s : Δ[0] ⟶ X.obj a) : IsCartesianAt p (𝟙 a) s := by
  rw [isCartesianAt_iff (t := s) (by simp)]
  have : fibreMap p (𝟙 a) (s := s) (t := s) (by simp) = 𝟙 _ :=
    hoPullback.hom_ext (by simp) (by simp) (by simp)
  rw [this]
  exact isWeakEquivalence_id _

/-- Two out of three, the composite and the second factor. -/
theorem IsCartesianAt.comp_iff {θ : a ⟶ b} {φ : b ⟶ c} {s : Δ[0] ⟶ X.obj a}
    (h : IsCartesianAt p θ s) : IsCartesianAt p (θ ≫ φ) s ↔ IsCartesianAt p φ (s ≫ X.map θ) := by
  rw [isCartesianAt_iff (θ := φ) (t := s ≫ X.map (θ ≫ φ)) (by simp), IsCartesianAt,
    ← fibreMap_comp θ φ (t := s ≫ X.map θ) (by simp) (by simp)]
  exact ⟨fun k => IsWeakEquivalence.of_comp_left h k, fun k => IsWeakEquivalence.comp h k⟩

/-- Two out of three, the composite and the first factor. -/
theorem IsCartesianAt.iff_comp {θ : a ⟶ b} {φ : b ⟶ c} {s : Δ[0] ⟶ X.obj a}
    (h : IsCartesianAt p φ (s ≫ X.map θ)) : IsCartesianAt p θ s ↔ IsCartesianAt p (θ ≫ φ) s := by
  rw [isCartesianAt_iff (θ := φ) (t := s ≫ X.map (θ ≫ φ)) (by simp)] at h
  rw [IsCartesianAt, IsCartesianAt, ← fibreMap_comp θ φ (t := s ≫ X.map θ) (by simp) (by simp)]
  exact ⟨fun k => IsWeakEquivalence.comp k h, fun k => IsWeakEquivalence.of_comp_right h k⟩

variable [∀ a, SSet.KanComplex (X.obj a)] [∀ a, SSet.KanComplex (Y.obj a)]

/-- Along a path of points. -/
theorem IsCartesianAt.of_path {θ : a ⟶ b} {γ : Δ[1] ⟶ X.obj a} (v w : Fin 2)
    (h : IsCartesianAt p θ (intervalVertex v ≫ γ)) : IsCartesianAt p θ (intervalVertex w ≫ γ) := by
  let F : hoPullback (p.app a) γ ⟶ hoPullback (p.app b) (γ ≫ X.map θ) :=
    hoPullback.map (Y.map θ) (𝟙 _) (X.map θ) (p.naturality θ).symm (by simp)
  have key : ∀ i : Fin 2, fibreMap p θ (s := intervalVertex i ≫ γ)
        (t := (intervalVertex i ≫ γ) ≫ X.map θ) (by simp) ≫
      hoPullback.map (f := p.app b) (g := (intervalVertex i ≫ γ) ≫ X.map θ) (f' := p.app b)
        (g' := γ ≫ X.map θ) (𝟙 _) (intervalVertex i) (𝟙 _) (by simp) (by simp) =
      hoPullback.map (f := p.app a) (g := intervalVertex i ≫ γ) (f' := p.app a)
        (g' := γ) (𝟙 _) (intervalVertex i) (𝟙 _) (by simp) (by simp) ≫ F :=
    fun i => hoPullback.hom_ext (by simp [F]) (by simp [F]) (by simp [F])
  have h₁ := fun i => isWeakEquivalence_hoPullback_map_const (p.app a) γ i
    (g := intervalVertex i ≫ γ) (by simp)
  have h₂ := fun i => isWeakEquivalence_hoPullback_map_const (p.app b) (γ ≫ X.map θ) i
    (g := (intervalVertex i ≫ γ) ≫ X.map θ) (by simp)
  have hF : IsWeakEquivalence F :=
    IsWeakEquivalence.of_comp_left (h₁ v) (key v ▸ IsWeakEquivalence.comp h (h₂ v))
  exact IsWeakEquivalence.of_comp_right (h₂ w) ((key w).symm ▸ (h₁ w).comp hF)

/-- The condition depends only on the path component of the point. -/
theorem isCartesianAt_congr {θ : a ⟶ b} {x y : (X.obj a) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    IsCartesianAt p θ (SSet.const x) ↔ IsCartesianAt p θ (SSet.const y) := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  rw [← intervalVertex_zero_comp_edge e, ← intervalVertex_one_comp_edge e]
  exact ⟨fun h => h.of_path 0 1, fun h => h.of_path 1 0⟩

end

section

variable {E P Q S T : SSet.{u}} (p : E ⟶ P) (s : S ⟶ P) (q : E ⟶ Q) (t : T ⟶ Q)

/-- Two conditions on the points of `E`, in either order. -/
def exchange :
    hoPullback (hoPullback.fst p s ≫ q) t ⟶ hoPullback (hoPullback.fst q t ≫ p) s :=
  hoPullback.mk
    (hoPullback.mk (hoPullback.fst _ _ ≫ hoPullback.fst p s) (hoPullback.snd _ _)
      (hoPullback.path _ _) (by simp [hoPullback.condition₀]) (by simp [hoPullback.condition₁]))
    (hoPullback.fst _ _ ≫ hoPullback.snd p s) (hoPullback.fst _ _ ≫ hoPullback.path p s)
    (by simp [hoPullback.condition₀]) (by simp [hoPullback.condition₁])

/-- Exchanging twice. -/
theorem exchange_exchange : exchange p s q t ≫ exchange q t p s = 𝟙 _ := by
  refine hoPullback.hom_ext (hoPullback.hom_ext ?_ ?_ ?_) ?_ ?_ <;> simp [exchange]

instance : IsIso (exchange p s q t) :=
  ⟨exchange q t p s, exchange_exchange .., exchange_exchange ..⟩

end

/-- Weakly contractible. -/
abbrev IsContractible (K : SSet.{u}) : Prop := IsWeakEquivalence (toUnit K)

/-- A map with weakly contractible homotopy fibres. -/
theorem isWeakEquivalence_of_isContractible {E B : SSet.{u}} [SSet.KanComplex E]
    [SSet.KanComplex B] {f : E ⟶ B}
    (h : ∀ b : B _⦋0⦌, IsContractible (hoPullback f (SSet.const b : Δ[0] ⟶ B))) :
    IsWeakEquivalence f := by
  refine isWeakEquivalence_of_hoFibres (e := f) (e' := 𝟙 B) (g := 𝟙 B) (isWeakEquivalence_id B)
    rfl fun b => ⟨b, rfl, SSet.const b, SSet.const b, by simp, rfl, ?_⟩
  exact IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_toUnit_hoFiber_of_isWeakEquivalence (isWeakEquivalence_id B) b) (h b)

/-- Homotopy fibres of a composite. -/
theorem isContractible_comp {E F B : SSet.{u}} [SSet.KanComplex E] [SSet.KanComplex F]
    [SSet.KanComplex B] (f : E ⟶ F) (g : F ⟶ B) (b : Δ[0] ⟶ B)
    (hg : IsContractible (hoPullback g b))
    (hf : ∀ q : Δ[0] ⟶ hoPullback g b, IsContractible (hoPullback f (q ≫ hoPullback.fst g b))) :
    IsContractible (hoPullback (f ≫ g) b) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := fibration_hoPullback_fst g b
  have := kanComplex_hoPullback g b
  have := kanComplex_hoPullback (f ≫ g) b
  have sq := (isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_of_isPullback_of_fibration_left (isPullback_hoPullback_map_fst f g b))
  refine (isWeakEquivalence_toUnit_iff (isWeakEquivalence_of_isContractible (f := hoPullback.map
    (f := f ≫ g) (g := b) (f' := g) (g' := b) f (𝟙 _) (𝟙 _) (by simp) (by simp)) fun q => ?_)).2 hg
  exact (isWeakEquivalence_toUnit_iff
    (TangleGeneral.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback sq (m := SSet.const q)
      (Category.id_comp _).symm)).2 (hf (SSet.const q))

/-- The vertices of an operator with a last vertex added to both sides. -/
def extendFun {n m : ℕ} (θ : Fin (n + 1) → Fin (m + 1)) : Fin (n + 2) → Fin (m + 2) :=
  Fin.lastCases (Fin.last _) fun i => (θ i).castSucc

/-- The last vertex goes to the last vertex. -/
theorem extendFun_last {n m : ℕ} (θ : Fin (n + 1) → Fin (m + 1)) :
    extendFun θ (Fin.last _) = Fin.last _ := by
  simp [extendFun]

/-- The old vertices go as before. -/
theorem extendFun_castSucc {n m : ℕ} (θ : Fin (n + 1) → Fin (m + 1)) (i : Fin (n + 1)) :
    extendFun θ i.castSucc = (θ i).castSucc := by
  simp [extendFun]

/-- An operator with a last vertex added to both sides. -/
def extend {n m : ℕ} (θ : Fin (n + 1) →o Fin (m + 1)) : Fin (n + 2) →o Fin (m + 2) :=
  ⟨extendFun θ, fun i j h => by
    induction j using Fin.lastCases with
    | last => rw [extendFun_last]; exact Fin.le_last _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd h (by simp)
      | cast i => rw [extendFun_castSucc, extendFun_castSucc]; exact θ.monotone h⟩

/-- Adjoining a last vertex. -/
def cone : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋n.len + 1⦌
  map θ := SimplexCategory.Hom.mk (extend θ.toOrderHom)
  map_id _ := SimplexCategory.Hom.ext _ _ <| OrderHom.ext _ _ <| funext <|
    Fin.lastCases (extendFun_last _) (extendFun_castSucc _)
  map_comp _ _ := SimplexCategory.Hom.ext _ _ <| OrderHom.ext _ _ <| funext <| Fin.lastCases
    ((extendFun_last _).trans (((congrArg _ (extendFun_last _)).trans (extendFun_last _)).symm))
    fun i => (extendFun_castSucc _ i).trans
      ((congrArg _ (extendFun_castSucc _ i)).trans (extendFun_castSucc _ _)).symm

/-- The old vertices. -/
def coneIncl : 𝟭 SimplexCategory ⟶ cone where
  app _ := SimplexCategory.Hom.mk ⟨Fin.castSucc, fun _ _ h => h⟩
  naturality _ _ _ := SimplexCategory.Hom.ext _ _ <| OrderHom.ext _ _ <| funext fun i =>
    (extendFun_castSucc _ i).symm

variable (X : SimplicialObject SSet.{u})

/-- Forgetting the last vertex. -/
def base : cone.op ⋙ X ⟶ X where
  app n := X.map (coneIncl.app n.unop).op
  naturality n m θ := by
    dsimp
    rw [← X.map_comp, ← X.map_comp]
    exact congrArg (fun k => X.map (Quiver.Hom.op k)) (coneIncl.naturality θ.unop).symm

variable {X}

/-- **The Segal condition, by cones.** -/
theorem isCartesianAt_last (hX : IsSegalSpace X) {n : ℕ} (s : Δ[0] ⟶ X _⦋n⦌) :
    IsCartesianAt (base X) (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op s := by
  have := hX.1 n
  have := hX.1 (n + 1)
  have := hX.1 0
  have := hX.1 1
  have h := (isHomotopyPullback_flip_iff _ _ _ _).1 (hX.2 n 1)
  have := kanComplex_stdSimplex_zero.{u}
  have e₁ : X.map (SimplexCategory.subinterval (n := n + 1) 0 n (by omega)).op =
      (base X).app (op ⦋n⦌) := map_op_eq_of_val fun i => by simp [val_subinterval_apply]; rfl
  have e₂ : X.map (SimplexCategory.subinterval (n := n + 1) n 1 le_rfl).op =
      (cone.op ⋙ X).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op :=
    map_op_eq_of_val fun i => by
      induction i using Fin.lastCases with
      | last =>
        refine Eq.trans ?_ (congrArg Fin.val (extendFun_last fun _ => Fin.last n)).symm
        simp [val_subinterval_apply, Nat.add_comm]
      | cast i =>
        refine Eq.trans ?_ (congrArg Fin.val (extendFun_castSucc (fun _ => Fin.last n) i)).symm
        simp [val_subinterval_apply]
  have e₃ : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = (base X).app (op ⦋0⦌) :=
    map_op_eq_of_val fun ⟨0, _⟩ => rfl
  rw [e₁, e₂, e₃] at h
  exact TangleGeneral.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback h (by simp)

/-- Operators that keep the last vertex. -/
theorem isCartesianAt_of_last (hX : IsSegalSpace X) {m n : ℕ} {θ : ⦋m⦌ ⟶ ⦋n⦌}
    (hθ : SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫ θ =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))
    (s : Δ[0] ⟶ X _⦋n⦌) : IsCartesianAt (base X) θ.op s := by
  refine (IsCartesianAt.iff_comp (isCartesianAt_last hX _)).2 ?_
  rw [← op_comp, hθ]
  exact isCartesianAt_last hX s

/-- The first vertex of a segment. -/
abbrev start (n : ℕ) : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0

/-- Precomposition with an arrow of a Segal space is an equivalence, for identity arrows. -/
theorem isCartesianAt_start_degenerate (hX : IsSegalSpace X) (s : Δ[0] ⟶ X _⦋0⦌) :
    IsCartesianAt (base X) (start 1).op (s ≫ X.σ 0) := by
  have h : IsCartesianAt (base X) (SimplexCategory.σ (0 : Fin 1)).op s :=
    isCartesianAt_of_last hX (Subsingleton.elim _ _) s
  refine h.comp_iff.1 ?_
  have e : start 1 ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ := Subsingleton.elim _ _
  rw [← op_comp, e]
  exact IsCartesianAt.id s

/-- The levels of a Segal space are Kan complexes. -/
theorem kanComplex_obj (hX : IsSegalSpace X) (a : SimplexCategoryᵒᵖ) : SSet.KanComplex (X.obj a) :=
  hX.1 a.unop.len

instance [∀ a, SSet.KanComplex (X.obj a)] (a : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((cone.op ⋙ X).obj a) :=
  inferInstanceAs (SSet.KanComplex (X.obj (cone.op.obj a)))

/-- **Precomposition with an invertible arrow** of a Segal space is an equivalence. -/
theorem isCartesianAt_start (hX : IsSegalSpace X) {e : (X _⦋1⦌) _⦋0⦌} (he : IsInvertible X e) :
    IsCartesianAt (base X) (start 1).op (SSet.const e) := by
  have := kanComplex_obj hX
  obtain ⟨σ, h₀₁, h₀₂, h₁₃⟩ := exists_tetrahedron_of_isInvertible X hX e he
  rw [← isCartesianAt_congr h₀₁]
  have k : ∀ {x : (X _⦋1⦌) _⦋0⦌} {y : (X _⦋0⦌) _⦋0⦌},
      SSet.π₀.mk x = SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) y) →
        IsCartesianAt (base X) (start 1).op (SSet.const x) := by
    intro x y h
    rw [isCartesianAt_congr h, ← SSet.const_comp]
    exact isCartesianAt_start_degenerate hX _
  have k₀₂ := k h₀₂
  have k₁₃ := k h₁₃
  rw [← SSet.const_comp] at k₀₂ k₁₃ ⊢
  generalize (SSet.const σ : Δ[0] ⟶ X _⦋3⦌) = T at k₀₂ k₁₃ ⊢
  -- the three maps of cones over the simplices `0123`, `012`, `01` and `0`
  have h₁ : IsCartesianAt (base X) ((SimplexCategory.δ (3 : Fin 4)).op ≫
      (SimplexCategory.δ (2 : Fin 3)).op) T := by
    refine (IsCartesianAt.iff_comp (isCartesianAt_last hX _)).2 ?_
    have e : ((SimplexCategory.δ (3 : Fin 4)).op ≫ (SimplexCategory.δ (2 : Fin 3)).op) ≫
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op =
        (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op ≫ (start 1).op := by
      simp only [← op_comp]
      exact congrArg Quiver.Hom.op (by ext a; fin_cases a; rfl)
    rw [e]
    exact (isCartesianAt_of_last hX (by ext a; fin_cases a; rfl) T).comp_iff.2 k₁₃
  have h₂ : IsCartesianAt (base X) ((SimplexCategory.δ (2 : Fin 3)).op ≫ (start 1).op)
      (T ≫ X.map (SimplexCategory.δ (3 : Fin 4)).op) := by
    have e : (SimplexCategory.δ (2 : Fin 3)).op ≫ (start 1).op =
        (SimplexCategory.δ (1 : Fin 3)).op ≫ (start 1).op := by
      simp only [← op_comp]
      exact congrArg Quiver.Hom.op (by ext a; fin_cases a; rfl)
    rw [e]
    refine (isCartesianAt_of_last hX (by ext a; fin_cases a; rfl) _).comp_iff.2 ?_
    rw [Category.assoc, ← Functor.map_comp, ← op_comp]
    convert k₀₂ using 4
    ext a; fin_cases a <;> rfl
  have h₃ : IsCartesianAt (base X) (start 1).op
      ((T ≫ X.map (SimplexCategory.δ (3 : Fin 4)).op) ≫
        X.map (SimplexCategory.δ (2 : Fin 3)).op) := by
    refine twoOutOfSix (f := fibreMap (base X) (SimplexCategory.δ (3 : Fin 4)).op (s := T)
        (t := T ≫ X.map (SimplexCategory.δ (3 : Fin 4)).op) (by simp))
      (g := fibreMap (base X) (SimplexCategory.δ (2 : Fin 3)).op
        (s := T ≫ X.map (SimplexCategory.δ (3 : Fin 4)).op) (by simp)) ?_ ?_
    · rw [fibreMap_comp _ _ _ _ (by simp)]
      exact (isCartesianAt_iff _).1 h₁
    · rw [fibreMap_comp _ _ _ _ (by simp)]
      exact (isCartesianAt_iff _).1 h₂
  rw [Category.assoc, ← Functor.map_comp, ← op_comp] at h₃
  convert h₃ using 4
  ext a; fin_cases a <;> rfl

/-- The triangles whose long edge is contracted to a point. -/
def cap (X : SimplicialObject SSet.{u}) : SSet.{u} :=
  hoPullback ((cone.op ⋙ X).map (start 1).op) (X.σ 0)

/-- The first edge of such a triangle. -/
def cap.first (X : SimplicialObject SSet.{u}) : cap X ⟶ X _⦋1⦌ :=
  hoPullback.fst _ _ ≫ (base X).app (op ⦋1⦌)

/-- **The right inverses of an invertible arrow** form a contractible space. -/
theorem isContractible_first (hX : IsSegalSpace X) {e : (X _⦋1⦌) _⦋0⦌} (he : IsInvertible X e) :
    IsContractible (hoPullback (cap.first X) (SSet.const e : Δ[0] ⟶ X _⦋1⦌)) := by
  have := kanComplex_obj hX
  have := kanComplex_stdSimplex_zero.{u}
  have h := isCartesianAt_start hX he
  let x : Δ[0] ⟶ X _⦋0⦌ := SSet.const e ≫ X.map (start 1).op
  have := kanComplex_hoPullback ((base X).app (op ⦋1⦌)) (SSet.const e : Δ[0] ⟶ _)
  have := kanComplex_hoPullback ((base X).app (op ⦋0⦌)) x
  have := kanComplex_hoPullback (𝟙 (X _⦋1⦌)) (X.σ 0)
  refine (isWeakEquivalence_toUnit_iff (isWeakEquivalence_of_isIso (exchange _ _ _ _))).2 ?_
  have k := isWeakEquivalence_hoPullback_map_fst h (hoPullback.fst ((base X).app (op ⦋0⦌)) x)
    (X.σ 0)
  rw [← hoPullback.map_fst (f' := (base X).app (op ⦋0⦌)) (g' := x)
    ((cone.op ⋙ X).map (start 1).op) (𝟙 _) (X.map (start 1).op) ((base X).naturality _).symm
    (Category.id_comp _).symm]
  refine (isWeakEquivalence_toUnit_iff k).2 ?_
  rw [← Category.comp_id (hoPullback.fst ((base X).app (op ⦋0⦌)) _)]
  refine (isWeakEquivalence_toUnit_iff (isWeakEquivalence_of_isIso (exchange _ _ _ _))).2 ?_
  have w : X.σ (0 : Fin 1) ≫ 𝟙 _ = 𝟙 _ ≫ X.σ (0 : Fin 1) := by simp
  have l : IsWeakEquivalence (hoPullback.lift w) :=
    (isWeakEquivalence_hoPullback_snd_of_isIso (𝟙 _) (X.σ 0)).of_comp_right (by
      rw [hoPullback.lift_snd]
      exact isWeakEquivalence_id _)
  have f : IsWeakEquivalence (hoPullback.fst (𝟙 (X _⦋1⦌)) (X.σ 0) ≫ (base X).app (op ⦋0⦌)) := by
    refine l.of_comp_left ((congrArg IsWeakEquivalence ?_).mpr (isWeakEquivalence_id (X _⦋0⦌)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (base X).app (op ⦋0⦌))
      (hoPullback.lift_fst w)).trans ((X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans
        (X.map_id _))))
    exact congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 ⦋0⦌))
  rw [eq_const_yonedaEquiv x]
  exact isWeakEquivalence_toUnit_hoFiber_of_isWeakEquivalence f _

/-- The faces `012` and `123` of a tetrahedron. -/
theorem isHomotopyPullback_faces (hX : IsSegalSpace X) :
    IsHomotopyPullback (X.map (SimplexCategory.δ (3 : Fin 4)).op)
      (X.map (SimplexCategory.δ (0 : Fin 4)).op) (X.map (SimplexCategory.δ (0 : Fin 3)).op)
      ((base X).app (op ⦋1⦌)) := by
  have e₁ : X.map (SimplexCategory.subinterval (n := 3) 0 2 (by omega)).op =
      X.map (SimplexCategory.δ (3 : Fin 4)).op := map_op_eq_of_val fun i => by fin_cases i <;> rfl
  have e₂ : X.map (SimplexCategory.subinterval (n := 3) 1 2 (by omega)).op =
      X.map (SimplexCategory.δ (0 : Fin 4)).op := map_op_eq_of_val fun i => by fin_cases i <;> rfl
  have e₃ : X.map (SimplexCategory.subinterval (n := 2) 1 1 (by omega)).op =
      X.map (SimplexCategory.δ (0 : Fin 3)).op := map_op_eq_of_val fun i => by fin_cases i <;> rfl
  have e₄ : X.map (SimplexCategory.subinterval (n := 2) 0 1 (by omega)).op =
      (base X).app (op ⦋1⦌) := map_op_eq_of_val fun i => by fin_cases i <;> rfl
  rw [← e₁, ← e₂, ← e₃, ← e₄]
  exact hX.isHomotopyPullback_overlap 1 1 1

/-- The long edge of a face. -/
theorem map_long_comp (i : Fin 4) (f : ⦋1⦌ ⟶ ⦋3⦌)
    (h : ∀ j : Fin 2, f j = SimplexCategory.δ i (![0, 2] j)) :
    X.map f.op = X.map (SimplexCategory.δ i).op ≫ (cone.op ⋙ X).map (start 1).op := by
  refine (congrArg (fun k => X.map (Quiver.Hom.op k)) ?_).trans (X.map_comp _ _)
  ext j
  fin_cases j
  · exact congrArg Fin.val (h 0)
  · exact congrArg Fin.val (h 1)

variable (X) in
/-- The second edge of a triangle with contracted long edge. -/
def cap.second : cap X ⟶ X _⦋1⦌ :=
  hoPullback.fst _ _ ≫ X.map (SimplexCategory.δ (0 : Fin 3)).op

variable (X) in
/-- The face `012` of a tetrahedron with contracted edges. -/
def front : contractedTetraSpace X ⟶ cap X :=
  hoPullback.map (X.map (SimplexCategory.δ (3 : Fin 4)).op) (fst _ _) (fst _ _)
    ((lift_fst _ _).trans (map_long_comp 3 _ (by decide))) (tensorHom_fst _ _)

variable (X) in
/-- The face `123` of a tetrahedron with contracted edges. -/
def back : contractedTetraSpace X ⟶ cap X :=
  hoPullback.map (X.map (SimplexCategory.δ (0 : Fin 4)).op) (snd _ _) (snd _ _)
    ((lift_snd _ _).trans (map_long_comp 0 _ (by decide))) (tensorHom_snd _ _)

/-- A tetrahedron with contracted edges is a pair of triangles with contracted long edges, the
second edge of the first being the first edge of the second. -/
theorem isHomotopyPullback_front_back (hX : IsSegalSpace X) :
    IsHomotopyPullback (front X) (back X) (cap.second X) (cap.first X) := by
  have := kanComplex_terminal.{u}
  have := kanComplex_obj hX
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X _⦋1⦌) (X _⦋1⦌)
  have h := (isHomotopyPullback_faces hX).hoPullback_map
    (isHomotopyPullback_fst_snd (X _⦋0⦌) (X _⦋0⦌)) (isHomotopyPullback_fst_snd (X _⦋1⦌) (X _⦋1⦌))
    (f := lift (X.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op)
      (X.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op))
    (f₁ := (cone.op ⋙ X).map (start 1).op) (f₂ := (cone.op ⋙ X).map (start 1).op)
    (f₀ := terminal.from _) (g := X.σ 0 ⊗ₘ X.σ 0) (g₁ := X.σ 0) (g₂ := X.σ 0) (g₀ := 𝟙 _)
    ((lift_fst _ _).trans (map_long_comp 3 _ (by decide)))
    ((lift_snd _ _).trans (map_long_comp 0 _ (by decide)))
    (terminal.hom_ext _ _) (terminal.hom_ext _ _) (tensorHom_fst _ _) (tensorHom_snd _ _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  have k := (isHomotopyPullback_comp_iff_of_isWeakEquivalence_base
    (isWeakEquivalence_hoPullback_fst_of_isIso _ (𝟙 _)) (IsHomotopyPullback.w h)).2 h
  exact (congrArg₂ (IsHomotopyPullback (front X) (back X)) (hoPullback.map_fst _ _ _ _ _)
    (hoPullback.map_fst _ _ _ _ _)).mp k

/-- **The inverses of an invertible arrow** form a contractible space. -/
theorem isContractible_front_first (hX : IsSegalSpace X) {e : (X _⦋1⦌) _⦋0⦌}
    (he : IsInvertible X e) :
    IsContractible (hoPullback (front X ≫ cap.first X) (SSet.const e : Δ[0] ⟶ X _⦋1⦌)) := by
  have := kanComplex_obj hX
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X _⦋1⦌) (X _⦋1⦌)
  have : SSet.KanComplex (cap X) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (contractedTetraSpace X) := kanComplex_hoPullback _ _
  refine isContractible_comp _ _ _ (isContractible_first hX he) fun q => ?_
  have sq := (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_front_back hX)
  refine (isWeakEquivalence_toUnit_iff
    (TangleGeneral.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback sq
    (Category.id_comp _).symm)).2 ?_
  obtain ⟨q, rfl⟩ : ∃ v, q = SSet.const v := ⟨_, eq_const_yonedaEquiv q⟩
  rw [SSet.const_comp, SSet.const_comp]
  refine isContractible_first hX ?_
  generalize hr : (hoPullback.fst (cap.first X) (SSet.const e : Δ[0] ⟶ X _⦋1⦌)).app (op ⦋0⦌) q = r
  have h₁ := hoPullback.π₀_mk_app_fst_eq _ _ q
  have h₂ := hoPullback.π₀_mk_app_fst_eq _ _ r
  rw [hr] at h₁
  have e₁ : X.δ (2 : Fin 3) = (base X).app (op ⦋1⦌) :=
    map_op_eq_of_val fun i => by fin_cases i <;> rfl
  have e₂ : X.δ (1 : Fin 3) = (cone.op ⋙ X).map (start 1).op :=
    map_op_eq_of_val fun i => by fin_cases i <;> rfl
  refine isInvertible_δ_zero_of_triangle hX ((hoPullback.fst _ _).app (op ⦋0⦌) r) ?_ ?_
  · rw [e₁]
    refine (isInvertible_congr_of_π₀_mk_eq hX.1 h₁).2 ?_
    simpa using he
  · rw [e₂]
    exact (isInvertible_congr_of_π₀_mk_eq hX.1 h₂).2 (isInvertible_degenerate _ _)

/-- The edge `01` is the first edge of the face `012`. -/
theorem front_comp_first : front X ≫ cap.first X = contractedTetraSpace.edge X := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (base X).app (op ⦋1⦌))
    (hoPullback.map_fst _ _ _ _ _)).trans ((Category.assoc _ _ _).trans
      (congrArg (hoPullback.fst _ _ ≫ ·) ((X.map_comp _ _).symm.trans ?_))))
  exact map_op_eq_of_val fun i => by fin_cases i <;> rfl

/-- The edge `01` of a tetrahedron with contracted edges is invertible. -/
theorem range_edge_le (hX : IsSegalSpace X) :
    SSet.Subcomplex.range (contractedTetraSpace.edge X) ≤ invSpace X :=
  range_le_invSpace _ fun v => (isInvertible_iff_π₀_mk_mem_range_mapπ₀_edge X hX _).2
    ⟨SSet.π₀.mk v, SSet.mapπ₀_mk _ _⟩

/-- **The space of invertible arrows.** For a Segal space the homotopy pullback of Lemma 1.14, which
computes the maps from the walking isomorphism, is the space of invertible arrows. -/
theorem isWeakEquivalence_edge (hX : IsSegalSpace X) :
    IsWeakEquivalence (SSet.Subcomplex.lift (contractedTetraSpace.edge X) (range_edge_le hX)) := by
  have := kanComplex_obj hX
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X _⦋1⦌) (X _⦋1⦌)
  have : SSet.KanComplex (contractedTetraSpace X) := kanComplex_hoPullback _ _
  have := kanComplex_invSpace hX.1
  have := fibration_invSpace_ι hX.1
  refine isWeakEquivalence_of_isContractible fun c => ?_
  have sq : IsHomotopyPullback (𝟙 _) (SSet.Subcomplex.lift (contractedTetraSpace.edge X)
      (range_edge_le hX)) (contractedTetraSpace.edge X) (invSpace X).ι := by
    have w := SSet.Subcomplex.lift_ι (contractedTetraSpace.edge X) (range_edge_le hX)
    refine isHomotopyPullback_of_isPullback_of_fibration
      ⟨⟨(Category.id_comp _).trans w.symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst)
        (fun s => Category.comp_id _) (fun s => ?_)
        fun s m h _ => (Category.comp_id m).symm.trans h⟩⟩
    rw [← cancel_mono (invSpace X).ι, Category.assoc, w, s.condition]
  refine (isWeakEquivalence_toUnit_iff
    (TangleGeneral.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback sq
    (Category.id_comp _).symm)).2 ?_
  rw [SSet.const_comp, ← front_comp_first]
  exact isContractible_front_first hX (isInvertible_of_mem_invSpace c.2)

/-- Invertible arrows joined by a path of arrows are joined by a path of invertible arrows. -/
theorem injective_mapπ₀_invSpace_ι (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) :
    Function.Injective (SSet.mapπ₀ (invSpace X).ι) := by
  intro x y h
  have := hX 1
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  refine SSet.π₀.sound (SSet.Edge.mk ⟨e.edge, ?_⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))
  refine (mem_invSpace_obj_iff_of_kanComplex X hX _ _ 0).2 ?_
  have k : (X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = x.1 :=
    (congrArg (fun θ => (X _⦋1⦌).map (Quiver.Hom.op θ) e.edge)
      (by ext i; fin_cases i; rfl)).trans e.src_eq
  exact k ▸ isInvertible_of_mem_invSpace x.2

/-- The map of a space to its set of path components. -/
abbrev toComponents (K : SSet.{u}) : K ⟶ discrete.obj (SSet.π₀ K) :=
  discreteHomEquiv.symm id

/-- A map on path components. -/
abbrev onComponents {K L : SSet.{u}} (f : K ⟶ L) :
    discrete.obj (SSet.π₀ K) ⟶ discrete.obj (SSet.π₀ L) :=
  discrete.map (↾(SSet.mapπ₀ f))

/-- A union of path components that a map reaches by a weak equivalence. -/
theorem exists_isHomotopyPullback_components {P I Y : SSet.{u}} [SSet.KanComplex Y]
    {l : P ⟶ I} (hl : IsWeakEquivalence l) {i : I ⟶ Y} {f : P ⟶ Y} (w : l ≫ i = f)
    (sq : IsPullback i (toComponents I) (toComponents Y) (onComponents i)) :
    ∃ q : I ⟶ discrete.obj (SSet.π₀ P),
      IsHomotopyPullback i q (toComponents Y) (onComponents f) := by
  subst w
  have : IsIso (onComponents l) := by
    have : IsIso (↾(SSet.mapπ₀ l)) := (isIso_iff_bijective _).2 hl.bijective_mapπ₀
    exact Functor.map_isIso discrete _
  have e : onComponents (l ≫ i) = onComponents l ≫ onComponents i := by
    rw [← Functor.map_comp]
    exact congrArg (fun k => discrete.map (↾k)) (funext fun c => SSet.mapπ₀_comp_apply _ _ _)
  refine ⟨toComponents I ≫ inv (onComponents l), ?_⟩
  rw [e, isHomotopyPullback_comp_iff_of_isWeakEquivalence_right (isWeakEquivalence_of_isIso _),
    Category.assoc, IsIso.inv_hom_id, Category.comp_id, isHomotopyPullback_iff sq.w,
    (hasConstantPaths_discrete _).isWeakEquivalence_hoPullback_lift_iff]
  exact isWeakEquivalence_of_isIso sq.isoPullback.hom

/-- The path components of the space of invertible arrows. -/
theorem isPullback_invSpace_ι (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) :
    IsPullback (invSpace X).ι (toComponents (invSpace X : SSet.{u})) (toComponents (X _⦋1⦌))
      (onComponents (invSpace X).ι) := by
  have t {K : SSet.{u}} (x : K _⦋0⦌) : (toComponents K).app (op ⦋0⦌) x = SSet.π₀.mk x :=
    discreteHomEquiv_symm_app id x
  have w : (invSpace X).ι ≫ toComponents (X _⦋1⦌) =
      toComponents (invSpace X : SSet.{u}) ≫ onComponents (invSpace X).ι :=
    discrete_hom_ext fun x => (t _).trans
      ((congrArg (SSet.mapπ₀ (invSpace X).ι) (t x)).trans (SSet.mapπ₀_mk _ _)).symm
  have hι (s : PullbackCone (toComponents (X _⦋1⦌)) (onComponents (invSpace X).ι)) :
      SSet.Subcomplex.range s.fst ≤ invSpace X := by
    refine range_le_invSpace _ fun v => ?_
    have h := (t (s.fst.app _ v)).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op ⦋0⦌)) v)
    obtain ⟨y, hy⟩ := SSet.π₀.mk_surjective (s.snd.app (op ⦋0⦌) v)
    refine (isInvertible_congr_of_π₀_mk_eq hX (h.trans ?_)).2 (isInvertible_of_mem_invSpace y.2)
    exact (congrArg (SSet.mapπ₀ (invSpace X).ι) hy.symm).trans (SSet.mapπ₀_mk _ _)
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => SSet.Subcomplex.lift s.fst (hι s))
    (fun s => SSet.Subcomplex.lift_ι _ _) (fun s => ?_) fun s m h _ => ?_⟩⟩
  · refine discrete_hom_ext fun v => (t _).trans (injective_mapπ₀_invSpace_ι hX ?_)
    refine (SSet.mapπ₀_mk _ _).trans ((t _).symm.trans ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op ⦋0⦌)) v
  · rw [← cancel_mono (invSpace X).ι, SSet.Subcomplex.lift_ι]
    exact h

/-- **The definition of the source.** The space of invertible arrows is the homotopy pullback of the
space of arrows over its path components, along the path components of the maps from the walking
isomorphism. -/
theorem exists_isHomotopyPullback_invSpace (hX : IsSegalSpace X) :
    ∃ q : (invSpace X : SSet.{u}) ⟶ discrete.obj (SSet.π₀ (contractedTetraSpace X)),
      IsHomotopyPullback (invSpace X).ι q (toComponents (X _⦋1⦌))
        (onComponents (contractedTetraSpace.edge X)) :=
  have := hX.1 1
  exists_isHomotopyPullback_components (isWeakEquivalence_edge hX) (SSet.Subcomplex.lift_ι _ _)
    (isPullback_invSpace_ι hX.1)

/-- **Complete Segal spaces.** A Segal space is complete exactly when its space of objects is, by
degenerate tetrahedra, the homotopy pullback of Lemma 1.14: every map from the walking isomorphism
is constant up to homotopy. -/
theorem isCompleteSegalSpace_iff (hX : IsSegalSpace X) :
    IsCompleteSegalSpace X ↔ IsHomotopyPullback
      (X.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op) (lift (𝟙 (X _⦋0⦌)) (𝟙 (X _⦋0⦌)))
      (lift (X.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op)
        (X.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op)) (X.σ 0 ⊗ₘ X.σ 0) := by
  have := kanComplex_obj hX
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X _⦋1⦌) (X _⦋1⦌)
  have w : X.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op ≫
      lift (X.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op)
        (X.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op) =
      lift (𝟙 (X _⦋0⦌)) (𝟙 (X _⦋0⦌)) ≫ (X.σ 0 ⊗ₘ X.σ 0) := by
    have e : ∀ f : ⦋1⦌ ⟶ ⦋3⦌, X.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op ≫ X.map f.op = X.σ 0 :=
      fun f => (X.map_comp _ _).symm.trans (congrArg (fun k => X.map (Quiver.Hom.op k))
        (Subsingleton.elim _ _))
    ext : 1
    · simp [e]
    · simp [e]
  have h : hoPullback.lift w ≫ SSet.Subcomplex.lift (contractedTetraSpace.edge X)
      (range_edge_le hX) = toInvSpace X := by
    rw [← cancel_mono (invSpace X).ι]
    refine (Category.assoc _ _ _).trans ((congrArg (hoPullback.lift w ≫ ·)
      (SSet.Subcomplex.lift_ι _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.lift_fst w)).trans ?_)
    refine ((X.map_comp _ _).symm.trans (congrArg (fun k => X.map (Quiver.Hom.op k))
      (Subsingleton.elim _ _))).trans (SSet.Subcomplex.lift_ι _ _).symm
  rw [isHomotopyPullback_iff w, IsCompleteSegalSpace, ← h]
  exact ⟨fun k => (isWeakEquivalence_edge hX).of_comp_right k.2,
    fun k => ⟨hX, IsWeakEquivalence.comp k (isWeakEquivalence_edge hX)⟩⟩

end Checks.InvertibleArrows
