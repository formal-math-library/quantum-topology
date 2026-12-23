import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.FullyFaithful
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent

/-!
# The restriction of the objects is fully faithful

The step `restrictObjects` of the underlying n-fold Segal space restricts the objects in the first
direction to the degenerate ones. It does not change the spaces of arrows between them.

## Main results

* `AdditionalLemmas.Completion.isFullyFaithful_restrictObjectsι`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace AdditionalLemmas.Completion

/-- The power by the two vertices of `⦋1⦌` is the product with itself. -/
instance isIso_lift_vertexPower_π (A : SSet.{u}) :
    IsIso (lift (vertexPower.π (op ⦋1⦌) A (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) A (1 : Fin 2))) :=
  ⟨vertexPower.lift (op ⦋1⦌) (Fin.cons (fst A A) fun _ => snd A A), by
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc, vertexPower.lift_π]
    refine Fin.cases ?_ (fun w => ?_) (v : Fin 2)
    · simp
    · obtain rfl : w = 0 := Subsingleton.elim _ _
      simp, by
    ext : 1
    · rw [Category.assoc, lift_fst, vertexPower.lift_π]
      simp
    · rw [Category.assoc, lift_snd, vertexPower.lift_π]
      exact (Category.id_comp _).symm⟩

/-- Let the objects of `A` over pairs of points of `Z` be restricted along `d : T ⟶ Z`, by homotopy
fibre products over copies `Z₁`, `Z₀` of `Z ⊗ Z` and `Z`. The arrows of the restriction are the
homotopy base change of `A` along the map of pairs of objects. -/
theorem isHomotopyPullback_restrict {A Z T Z₁ T₁ Z₀ T₀ : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex Z] [SSet.KanComplex T] [SSet.KanComplex Z₁] [SSet.KanComplex T₁]
    [SSet.KanComplex Z₀] [SSet.KanComplex T₀] {e : A ⟶ Z ⊗ Z} {v : A ⟶ Z₁} {z : Z₁ ⟶ Z ⊗ Z}
    {t : T₁ ⟶ T ⊗ T} {d : T ⟶ Z} {d₁ : T₁ ⟶ Z₁} {r : Z ⟶ Z₀} {s : T ⟶ T₀} {d₀ : T₀ ⟶ Z₀}
    (hz : IsWeakEquivalence z) (ht : IsWeakEquivalence t) [IsIso r] (hs : IsWeakEquivalence s)
    (hv : v ≫ z = e) (hd₁ : d₁ ≫ z = t ≫ (d ⊗ₘ d)) (hd₀ : d ≫ r = s ≫ d₀)
    {i j : hoPullback v d₁ ⟶ hoPullback r d₀}
    (hi : i = hoPullback.map (e ≫ fst Z Z) (t ≫ fst T T ≫ s) (z ≫ fst Z Z ≫ r)
      (by rw [← hv, Category.assoc, Category.assoc])
      (by rw [reassoc_of% hd₁, tensorHom_fst_assoc, hd₀, Category.assoc, Category.assoc]))
    (hj : j = hoPullback.map (e ≫ snd Z Z) (t ≫ snd T T ≫ s) (z ≫ snd Z Z ≫ r)
      (by rw [← hv, Category.assoc, Category.assoc])
      (by rw [reassoc_of% hd₁, tensorHom_snd_assoc, hd₀, Category.assoc, Category.assoc])) :
    IsHomotopyPullback (hoPullback.fst v d₁) (lift i j) e
      (hoPullback.fst r d₀ ⊗ₘ hoPullback.fst r d₀) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_tensor Z Z
  have := kanComplex_tensor T T
  have hT := SSet.stdSimplex.isTerminalObj₀.{u}
  have w : ∀ {K L : SSet.{u}} (a : K ⟶ L) (b : L ⟶ Δ[0]) (c : K ⟶ Δ[0]) (f : Δ[0] ⟶ Δ[0]),
      a ≫ b = c ≫ f := fun _ _ _ _ => hT.hom_ext _ _
  have sq : ∀ {K L : SSet.{u}} {k : K ⟶ L}, IsWeakEquivalence k →
      IsHomotopyPullback (hT.from K) k (𝟙 Δ[0]) (hT.from L) := fun hk =>
    (isHomotopyPullback_iff_of_isWeakEquivalence_left _ _ (isWeakEquivalence_id _) _).2
      ⟨hT.hom_ext _ _, hk⟩
  have key := (isHomotopyPullback_id_id e).hoPullback_map (sq ht) (sq hz)
    (f := v) (f₁ := hT.from A) (f₂ := 𝟙 _) (f₀ := hT.from _) (g := d₁) (g₁ := 𝟙 _) (g₂ := d ⊗ₘ d)
    (g₀ := 𝟙 _) (hT.hom_ext _ _) (by simp [hv]) (hT.hom_ext _ _) (hT.hom_ext _ _) (hT.hom_ext _ _)
    hd₁ (hT.hom_ext _ _) (hT.hom_ext _ _)
  let β : hoPullback (𝟙 (Z ⊗ Z)) (d ⊗ₘ d) ⟶ hoPullback r d₀ ⊗ hoPullback r d₀ :=
    lift (hoPullback.map (fst Z Z) (fst T T ≫ s) (fst Z Z ≫ r) (by simp) (by simp [hd₀]))
      (hoPullback.map (snd Z Z) (snd T T ≫ s) (snd Z Z ≫ r) (by simp) (by simp [hd₀]))
  have hβ : IsWeakEquivalence β := by
    have h := isWeakEquivalence_hoPullback_snd_of_isIso r d₀
    refine (isWeakEquivalence_tensorHom h h).of_comp_right (f := β) ?_
    have e : β ≫ (hoPullback.snd r d₀ ⊗ₘ hoPullback.snd r d₀) =
        hoPullback.snd (𝟙 (Z ⊗ Z)) (d ⊗ₘ d) ≫ (s ⊗ₘ s) := by
      ext : 1 <;> simp [β]
    rw [e]
    exact (isWeakEquivalence_hoPullback_snd_of_isIso _ _).comp (isWeakEquivalence_tensorHom hs hs)
  have hαγ : ∀ K : SSet.{u}, IsWeakEquivalence (hoPullback.fst (hT.from K) (𝟙 Δ[0])) := fun K =>
    isWeakEquivalence_hoPullback_fst_of_isIso _ _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _) (hαγ A) hβ
    (hαγ (Z ⊗ Z)) ?_ ?_ ?_ ?_ key.w ?_).1 key
  · simp
  · ext : 1
    · simp [β, hi, hoPullback.map_comp]
    · simp [β, hj, hoPullback.map_comp]
  · simp
  · ext : 1 <;> simp [β]
  · ext : 1 <;> simp [hi, hj]

variable {n : ℕ} (S : SimplicialObject (NUpleSimplicialSpace.{u} n))

/-- The restriction of the objects of a simplicial object in n-uple simplicial spaces to the
degenerate ones is fully faithful at every index. -/
theorem isFullyFaithful_restrictObjectsι (hS : ∀ a k, SSet.KanComplex ((S.obj a).obj k))
    (κ : (Fin n → SimplexCategory)ᵒᵖ) : IsFullyFaithful
      (Functor.whiskerRight ((restrictObjectsι n).app S) ((evaluation _ _).obj κ)) := by
  have := hS
  let Z := (S.obj (op ⦋0⦌)).obj κ
  let T := (S.obj (op ⦋0⦌)).obj (op (zeroIndex n))
  let d : T ⟶ Z := (S.obj (op ⦋0⦌)).map (toZero κ.unop).op
  let v : (S.obj (op ⦋1⦌)).obj κ ⟶ (vertexPower.obj (op ⦋1⦌)).obj Z :=
    (((vertexMaps n).app S).app (op ⦋1⦌)).app κ
  let r : Z ⟶ (vertexPower.obj (op ⦋0⦌)).obj Z := (((vertexMaps n).app S).app (op ⦋0⦌)).app κ
  let s : T ⟶ (vertexPower.obj (op ⦋0⦌)).obj T :=
    (((vertexMaps n).app S).app (op ⦋0⦌)).app (op (zeroIndex n))
  have : IsIso r := isIso_vertexMaps_app_app_zero S κ
  have : IsIso s := isIso_vertexMaps_app_app_zero S (op (zeroIndex n))
  have := kanComplex_vertexPower (op ⦋0⦌) T
  have := kanComplex_vertexPower (op ⦋0⦌) Z
  have := kanComplex_vertexPower (op ⦋1⦌) T
  have := kanComplex_vertexPower (op ⦋1⦌) Z
  have he : d ≫ r = s ≫ (vertexPower.obj (op ⦋0⦌)).map d :=
    (((vertexMaps n).app S).app (op ⦋0⦌)).naturality (toZero κ.unop).op
  have hs : ∀ i : Fin 1, s ≫ vertexPower.π (op ⦋0⦌) T i = 𝟙 _ :=
    vertexMaps_app_app_zero_π S (op (zeroIndex n))
  let π : ∀ W : SSet.{u}, (vertexPower.obj (op ⦋1⦌)).obj W ⟶ W ⊗ W := fun W =>
    lift (vertexPower.π (op ⦋1⦌) W (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) W (1 : Fin 2))
  have hπ : ∀ W, IsWeakEquivalence (π W) := fun W =>
    have := isIso_lift_vertexPower_π W
    isWeakEquivalence_of_isIso _
  refine isHomotopyPullback_restrict (v := v) (d := d) (d₁ := (vertexPower.obj (op ⦋1⦌)).map d)
    (r := r) (s := s) (d₀ := (vertexPower.obj (op ⦋0⦌)).map d) (hπ Z) (hπ T)
    (isWeakEquivalence_of_isIso _) ?_ ?_ he ?_ ?_
  · ext : 1 <;> rfl
  · ext : 1 <;> simp [π, vertexPower.map_π]
  · obtain ⟨_, _, e⟩ := vertexMaps_restrictObjects_π S (op ⦋1⦌) κ (0 : Fin 2) s hs he
    exact e.trans (hoPullback.map_congr _ _ rfl rfl rfl)
  · obtain ⟨_, _, e⟩ := vertexMaps_restrictObjects_π S (op ⦋1⦌) κ (1 : Fin 2) s hs he
    exact e.trans (hoPullback.map_congr _ _ rfl rfl rfl)

end AdditionalLemmas.Completion
