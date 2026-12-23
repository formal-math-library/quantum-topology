import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.VertexPowerSegal
import Canon.Lemmas.HigherFusion.Condensation.FibreSquare

/-!
# Base change along maps of spaces of objects

The powers of a Kan complex by the vertices of the first index form an n-fold Segal space. A map
that is levelwise the base change of a map `π` along a map `α` of n-fold Segal spaces has an
n-fold Segal space as source. When `α` is an equivalence where the first index vanishes and the
levels of the source and target of `π` are determined there by the ends of an arrow, the map
induces levelwise weak equivalences of all spaces of arrows, so it is a Dwyer–Kan equivalence as
soon as it meets every class of objects.

## Main definitions

* `HigherFusion.Condensation.firstPower n Z`: the powers by the vertices of the first index.

## Main results

* `HigherFusion.Condensation.isNFoldSegal_firstPower`
* `HigherFusion.Condensation.isNFoldSegal_of_isHomotopyPullback`
* `HigherFusion.Condensation.isWeakEquivalence_homSpaceMap_of_baseChange`
* `HigherFusion.Condensation.isDwyerKanEquivalence_of_baseChange`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The powers of `Z` by the vertices of the first index. -/
def firstPower (n : ℕ) (Z : SSet.{u}) : NUpleSimplicialSpace.{u} (n + 1) :=
  (Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).op ⋙ vertexPower.flip.obj Z

/-- The powers of a Kan complex by the vertices of the first index form an n-fold Segal space. -/
theorem isNFoldSegal_firstPower (Z : SSet.{u}) [SSet.KanComplex Z] :
    IsNFoldSegal (firstPower n Z) := by
  refine ⟨fun i k => ?_, fun i k l => ?_⟩
  · change IsSegalSpace ((if (0 : Fin (n + 1)) = i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (k 0)).op ⋙ vertexPower.flip.obj Z)
    split_ifs with hi
    · exact isSegalSpace_vertexPower_flip_obj Z
    · have := kanComplex_vertexPower (op (k 0)) Z
      exact IsSegalSpace.of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by simp)
        (isSegalSpace_const ((vertexPower.obj (op (k 0))).obj Z))
  · obtain ⟨c, e⟩ : ∃ c, freezeFunctor i k ⋙ Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0 =
        (Functor.const _).obj c := by
      change ∃ c, (if (0 : Fin (n + 1)) < i then _ else _) = _
      split_ifs with h₁ h₂
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact absurd (Fin.pos_iff_ne_zero.2 (Ne.symm h₂)) h₁
    have : IsIso ((freezeFunctor i k ⋙
        Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).map (toZero l)) := by
      rw [Functor.congr_hom e (toZero l)]
      exact IsIso.comp_isIso' inferInstance
        (IsIso.comp_isIso' (inferInstanceAs (IsIso (𝟙 c))) inferInstance)
    exact @isWeakEquivalence_of_isIso _ _ _ (Functor.map_isIso (vertexPower.flip.obj Z)
      ((freezeFunctor i k ⋙
        Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).map (toZero l)).op)

variable {Q A P B : NUpleSimplicialSpace.{u} (n + 1)} {a : Q ⟶ A} {b : Q ⟶ P} {α : A ⟶ B}
  {π : P ⟶ B}

/-- A levelwise homotopy pullback of n-fold Segal spaces with Kan levels is one. -/
theorem isNFoldSegal_of_isHomotopyPullback
    (hsq : ∀ K, IsHomotopyPullback (a.app K) (b.app K) (α.app K) (π.app K))
    (hA : IsNFoldSegal A) (hP : IsNFoldSegal P) (hB : IsNFoldSegal B)
    (kQ : ∀ K, SSet.KanComplex (Q.obj K)) : IsNFoldSegal Q := by
  have kA : ∀ K, SSet.KanComplex (A.obj K) := fun K => hA.1.kanComplex_obj 0 _
  have kP : ∀ K, SSet.KanComplex (P.obj K) := fun K => hP.1.kanComplex_obj 0 _
  have kB : ∀ K, SSet.KanComplex (B.obj K) := fun K => hB.1.kanComplex_obj 0 _
  let ℓ : Q ⟶ hoPullbackFunctor α π :=
    { app := fun K => hoPullback.lift (hsq K).w
      naturality := fun K K' φ => by
        change Q.map φ ≫ hoPullback.lift (hsq K').w =
          hoPullback.lift (hsq K).w ≫ hoPullback.map (A.map φ) (P.map φ) (B.map φ)
            (α.naturality φ).symm (π.naturality φ).symm
        rw [hoPullback.comp_lift, hoPullback.lift_map]
        exact hoPullback.lift_congr _ (a.naturality φ) (b.naturality φ) }
  refine (isNFoldSegal_iff_of_levelwise ℓ kQ
    (fun K => kanComplex_hoPullback (α.app K) (π.app K)) fun K => ?_).2
    (isNFoldSegal_hoPullbackFunctor α π hA hB hP)
  exact (hsq K).isWeakEquivalence_lift

/-- In a homotopy pullback square whose columns end in weak equivalences, the first row compares
the homotopy fibres of its ends when the ends of `b` and `α` are weakly equivalent. -/
theorem isWeakEquivalence_hoPullback_map_of_ends {Q₁ A₁ P₁ B₁ EQ EA EP EB T : SSet.{u}}
    [SSet.KanComplex Q₁] [SSet.KanComplex A₁] [SSet.KanComplex EQ] [SSet.KanComplex EA]
    [SSet.KanComplex EP] [SSet.KanComplex EB] [SSet.KanComplex T]
    {a₁ : Q₁ ⟶ A₁} {b₁ : Q₁ ⟶ P₁} {α₁ : A₁ ⟶ B₁} {π₁ : P₁ ⟶ B₁} {eQ : Q₁ ⟶ EQ} {eA : A₁ ⟶ EA}
    {eP : P₁ ⟶ EP} {eB : B₁ ⟶ EB} {a₀ : EQ ⟶ EA} {b₀ : EQ ⟶ EP} {α₀ : EA ⟶ EB} {π₀ : EP ⟶ EB}
    (h : IsHomotopyPullback a₁ b₁ α₁ π₁) (ha : eQ ≫ a₀ = a₁ ≫ eA) (hb : b₁ ≫ eP = eQ ≫ b₀)
    (hα : α₁ ≫ eB = eA ≫ α₀) (hπ : π₁ ≫ eB = eP ≫ π₀) (h₀ : a₀ ≫ α₀ = b₀ ≫ π₀)
    (hP : IsWeakEquivalence eP) (hB : IsWeakEquivalence eB) (hb₀ : IsWeakEquivalence b₀)
    (hα₀ : IsWeakEquivalence α₀) {y : T ⟶ EQ} {y' : T ⟶ EA} (hy : y ≫ a₀ = 𝟙 T ≫ y') :
    IsWeakEquivalence (hoPullback.map a₁ (𝟙 T) a₀ ha hy) := by
  obtain rfl : y' = y ≫ a₀ := by rw [hy, Category.id_comp]
  have hs : IsHomotopyPullback a₁ (eQ ≫ b₀) (eA ≫ α₀) π₀ := by
    refine (isHomotopyPullback_iff_of_isWeakEquivalence (ω := 𝟙 _) (α := 𝟙 _)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) hP hB (by simp) (by simp [hb])
      (by simp [hα]) hπ h.w ?_).1 h
    rw [← hα, reassoc_of% h.w, hπ, ← Category.assoc, hb]
  have h₁ : IsWeakEquivalence (hoPullback.map (f := eQ) (g := y) (f' := eQ ≫ b₀) (g' := y ≫ b₀)
      (𝟙 _) (𝟙 _) b₀ (Category.id_comp _).symm (Category.id_comp _).symm) :=
    isWeakEquivalence_hoPullback_map_base hb₀ _ _
  have h₂ := isWeakEquivalence_hoPullback_map_of_isHomotopyPullback hs (y ≫ b₀)
    (y' := (y ≫ a₀) ≫ α₀) (by simp [h₀])
  have h₃ : IsWeakEquivalence (hoPullback.map (f := eA) (g := y ≫ a₀) (f' := eA ≫ α₀)
      (g' := (y ≫ a₀) ≫ α₀) (𝟙 _) (𝟙 _) α₀ (Category.id_comp _).symm (Category.id_comp _).symm) :=
    isWeakEquivalence_hoPullback_map_base hα₀ _ _
  refine IsWeakEquivalence.of_comp_right h₃ ?_
  have e := h₁.comp h₂
  rw [hoPullback.map_comp] at e
  rw [hoPullback.map_comp]
  convert e using 2; simp

/-- A map commutes with the ends of arrows, level by level. -/
theorem curryMap_ends {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ((curryMap f).app (op ⦋1⦌)).app k ≫
        (lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k =
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k ≫
        (((curryMap f).app (op ⦋0⦌)).app k ⊗ₘ ((curryMap f).app (op ⦋0⦌)).app k) := by
  refine NatTrans.congr_app (α := (curryMap f).app (op ⦋1⦌) ≫ lift
      (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (β := lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
      ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌))) ?_ k
  rw [comp_lift, lift_map, (curryMap f).naturality, (curryMap f).naturality]

/-- The objects of the space of arrows between images, as images. -/
theorem objPoint_lift_app {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (x x' : X.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (lift (X.objPoint x) (X.objPoint x')).app k ≫
        (((curryMap f).app (op ⦋0⦌)).app k ⊗ₘ ((curryMap f).app (op ⦋0⦌)).app k) =
      (lift (Y.objPoint (objMap f x)) (Y.objPoint (objMap f x'))).app k := by
  refine NatTrans.congr_app (α := lift (X.objPoint x) (X.objPoint x') ≫
    ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)))
    (β := lift (Y.objPoint (objMap f x)) (Y.objPoint (objMap f x'))) ?_ k
  rw [lift_map, objPoint_comp_curryMap, objPoint_comp_curryMap]

/-- **A base change along objects is fully faithful.** -/
theorem isWeakEquivalence_homSpaceMap_of_baseChange
    (hsq : ∀ K, IsHomotopyPullback (a.app K) (b.app K) (α.app K) (π.app K))
    (kQ : ∀ K, SSet.KanComplex (Q.obj K)) (kA : ∀ K, SSet.KanComplex (A.obj K))
    (kP : ∀ K, SSet.KanComplex (P.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (h₀ : ∀ k : (Fin n → SimplexCategory)ᵒᵖ,
      IsWeakEquivalence (((curryMap α).app (op ⦋0⦌)).app k))
    (hP : ∀ k, IsWeakEquivalence ((lift (P.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (P.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k))
    (hB : ∀ k, IsWeakEquivalence ((lift (B.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (B.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k))
    (x x' : Q.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMap a x x').app k) := by
  have kQ₁ : SSet.KanComplex ((Q.curry _⦋1⦌).obj k) := kQ _
  have kQ₀ : SSet.KanComplex ((Q.curry _⦋0⦌).obj k) := kQ _
  have kA₁ : SSet.KanComplex ((A.curry _⦋1⦌).obj k) := kA _
  have kA₀ : SSet.KanComplex ((A.curry _⦋0⦌).obj k) := kA _
  have kP₁ : SSet.KanComplex ((P.curry _⦋1⦌).obj k) := kP _
  have kP₀ : SSet.KanComplex ((P.curry _⦋0⦌).obj k) := kP _
  have kB₁ : SSet.KanComplex ((B.curry _⦋1⦌).obj k) := kB _
  have kB₀ : SSet.KanComplex ((B.curry _⦋0⦌).obj k) := kB _
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj k) :=
    kanComplex_stdSimplex_zero
  have := kanComplex_tensor ((Q.curry _⦋0⦌).obj k) ((Q.curry _⦋0⦌).obj k)
  have : SSet.KanComplex ((Q.curry _⦋0⦌ ⊗ Q.curry _⦋0⦌).obj k) :=
    kanComplex_tensor ((Q.curry _⦋0⦌).obj k) ((Q.curry _⦋0⦌).obj k)
  have := kanComplex_tensor ((A.curry _⦋0⦌).obj k) ((A.curry _⦋0⦌).obj k)
  have : SSet.KanComplex ((A.curry _⦋0⦌ ⊗ A.curry _⦋0⦌).obj k) :=
    kanComplex_tensor ((A.curry _⦋0⦌).obj k) ((A.curry _⦋0⦌).obj k)
  have := kanComplex_tensor ((P.curry _⦋0⦌).obj k) ((P.curry _⦋0⦌).obj k)
  have : SSet.KanComplex ((P.curry _⦋0⦌ ⊗ P.curry _⦋0⦌).obj k) :=
    kanComplex_tensor ((P.curry _⦋0⦌).obj k) ((P.curry _⦋0⦌).obj k)
  have := kanComplex_tensor ((B.curry _⦋0⦌).obj k) ((B.curry _⦋0⦌).obj k)
  have : SSet.KanComplex ((B.curry _⦋0⦌ ⊗ B.curry _⦋0⦌).obj k) :=
    kanComplex_tensor ((B.curry _⦋0⦌).obj k) ((B.curry _⦋0⦌).obj k)
  let a₀ := ((curryMap a).app (op ⦋0⦌)).app k
  let b₀ := ((curryMap b).app (op ⦋0⦌)).app k
  let α₀ := ((curryMap α).app (op ⦋0⦌)).app k
  let π₀' := ((curryMap π).app (op ⦋0⦌)).app k
  have hα₀ : IsWeakEquivalence α₀ := h₀ k
  -- the map of levels `0` to the factor `P`
  have hb₀ : IsWeakEquivalence b₀ := by
    have hs : IsHomotopyPullback a₀ b₀ α₀ π₀' := hsq _
    have e : b₀ = hoPullback.lift hs.w ≫ hoPullback.snd α₀ π₀' := (hoPullback.lift_snd _).symm
    rw [e]
    exact hs.isWeakEquivalence_lift.comp
      (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hα₀ π₀')
  have hz : a₀ ≫ α₀ = b₀ ≫ π₀' := (hsq _).w
  exact isWeakEquivalence_hoPullback_map_of_ends (a₀ := a₀ ⊗ₘ a₀) (hsq _) (curryMap_ends a k).symm
    (curryMap_ends b k) (curryMap_ends α k) (curryMap_ends π k)
    ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg (fun t => t ⊗ₘ t) hz).trans
      (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm)) (hP k) (hB k)
        (isWeakEquivalence_tensorHom_of_kanComplex hb₀ hb₀)
    (isWeakEquivalence_tensorHom_of_kanComplex hα₀ hα₀)
    ((objPoint_lift_app a x x' k).trans (Category.id_comp _).symm)

/-- A base change along objects that meets every component of objects is a Dwyer–Kan
equivalence. -/
theorem isDwyerKanEquivalence_of_baseChange
    (hsq : ∀ K, IsHomotopyPullback (a.app K) (b.app K) (α.app K) (π.app K))
    (hA : IsNFoldSegal A) (hP' : IsNFoldSegal P) (hB' : IsNFoldSegal B)
    (kQ : ∀ K, SSet.KanComplex (Q.obj K))
    (h₀ : ∀ k : (Fin n → SimplexCategory)ᵒᵖ,
      IsWeakEquivalence (((curryMap α).app (op ⦋0⦌)).app k))
    (hP : ∀ k, IsWeakEquivalence ((lift (P.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (P.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k))
    (hB : ∀ k, IsWeakEquivalence ((lift (B.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (B.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k))
    (hsurj : ∀ y : A.Obj, ∃ x : Q.Obj, IsEquivalentObj A (objMap a x) y) :
    IsDwyerKanEquivalence a :=
  ⟨hsurj, fun x x' => isDwyerKanEquivalence_of_forall_isWeakEquivalence _
    (kanComplex_homSpace_obj kQ x x')
    (kanComplex_homSpace_obj (fun _ => hA.1.kanComplex_obj 0 _) _ _)
    (isWeakEquivalence_homSpaceMap_of_baseChange hsq kQ (fun _ => hA.1.kanComplex_obj 0 _)
      (fun _ => hP'.1.kanComplex_obj 0 _) (fun _ => hB'.1.kanComplex_obj 0 _) h₀ hP hB x x')⟩

end HigherFusion.Condensation
