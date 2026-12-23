import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.SSet.KanHomotopy

/-!
# A fibrant Δ-space is its own fibrant replacement, for the Segal maps

For an injectively fibrant Δ-space `X` and a levelwise weak equivalence `j : X ⟶ R`, there is a
map `r : R ⟶ X` with a natural homotopy from `𝟙 X` to `j ≫ r` (from the mapping cylinder of `j`).
So the Segal map `X_{a+b} ⟶ X_a ×_{X_0} X_b` of `X` is a retract up to homotopy of that of `R`,
and is a weak equivalence when that of `R` is. The test
`CategoryTheory.SimplicialPresheaf.isSegalSpecial_iff_of_fibrant` uses these lemmas.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial CategoryTheory.FinPointed
noncomputable section
universe u

namespace GammaSegalSanity

open SSet CartesianMonoidalCategory MonoidalClosed SSet.KanHomotopy

/-- A homotopy given by its map `X ⊗ Δ[1] ⟶ Y` and its two ends.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
def homotopyMk {X Y : SSet.{u}} {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y) (h₀ : SSet.ι₀ ≫ h = f)
    (h₁ : SSet.ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx

/-- A homotopy followed by a map is a homotopy of the composites.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
def homotopyPostcomp {X Y Y' : SSet.{u}} {a b : X ⟶ Y} (H : SSet.Homotopy a b) (e : Y ⟶ Y') :
    SSet.Homotopy (a ≫ e) (b ≫ e) :=
  homotopyMk (H.h ≫ e) (by rw [SSet.Homotopy.h₀_assoc]) (by rw [SSet.Homotopy.h₁_assoc])

/-- A retract up to homotopy of a weak equivalence is a weak equivalence: `f` is such a
retract of `g` through `i, p` on the sources and `i', p'` on the targets; the square of `i, i'`
commutes strictly.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem weakEquivalences_of_homotopyRetract {A B A' B' : SSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'}
    (i : A ⟶ A') (p : A' ⟶ A) (i' : B ⟶ B') (p' : B' ⟶ B) (h₁ : f ≫ i' = i ≫ g)
    (h₂ : Nonempty (SSet.Homotopy (p ≫ f) (g ≫ p')))
    (hp : Nonempty (SSet.Homotopy (𝟙 A) (i ≫ p)))
    (hp' : Nonempty (SSet.Homotopy (𝟙 B) (i' ≫ p')))
    (hg : SSet.weakEquivalences g) : SSet.weakEquivalences f := by
  intro Z hZ
  have : KanComplex Z := hZ
  refine ⟨fun u => ?_, fun k k' H => ?_⟩
  · obtain ⟨h', ⟨G⟩⟩ := (hg Z hZ).1 (p ≫ u)
    refine ⟨i' ≫ h', ?_⟩
    have e : f ≫ i' ≫ h' = i ≫ g ≫ h' := by rw [reassoc_of% h₁]
    have K := homotopyPostcomp hp.some u
    rw [Category.id_comp, Category.assoc] at K
    rw [e]
    exact homotopy_trans ⟨homotopyPrecomp i G⟩ (homotopy_symm ⟨K⟩)
  · have A₁ := homotopyPostcomp h₂.some k
    have A₂ := homotopyPostcomp h₂.some k'
    rw [Category.assoc, Category.assoc] at A₁ A₂
    have B₀ : Nonempty (SSet.Homotopy (g ≫ p' ≫ k) (g ≫ p' ≫ k')) :=
      homotopy_trans (homotopy_trans (homotopy_symm ⟨A₁⟩) ⟨homotopyPrecomp p H.some⟩) ⟨A₂⟩
    have C := (hg Z hZ).2 _ _ B₀
    have K := homotopyPostcomp hp'.some k
    have K' := homotopyPostcomp hp'.some k'
    rw [Category.id_comp, Category.assoc] at K K'
    exact homotopy_trans (homotopy_trans ⟨K⟩ ⟨homotopyPrecomp i' C.some⟩) (homotopy_symm ⟨K'⟩)

/-- In a pushout of types along an injection `t`, the leg `r` out of the target of `t` is
injective at every
element outside the image of `t`.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem types_inl_injective_off {S X₁ X₂ P : Type u} {t : S ⟶ X₁} {l : S ⟶ X₂}
    {r : X₁ ⟶ P} {b : X₂ ⟶ P} (h : IsPushout t l r b) (ht : Function.Injective t) {x y : X₁}
    (hx : x ∉ Set.range t) (hxy : r x = r y) : x = y := by
  have : Mono t := (mono_iff_injective t).2 ht
  have hd : r ≫ h.desc (Types.Pushout.inl t l) (Types.Pushout.inr t l)
      (Types.Pushout.condition t l) = Types.Pushout.inl t l := h.inl_desc _ _ _
  have e' : Types.Pushout.inl t l x = Types.Pushout.inl t l y := by
    rw [← hd]
    exact congrArg (h.desc (Types.Pushout.inl t l) (Types.Pushout.inr t l)
      (Types.Pushout.condition t l)) hxy
  rcases (Types.Pushout.inl_rel'_inl_iff t l x y).1
      ((Types.Pushout.quot_mk_eq_iff t l _ _).1 e') with h | ⟨x₀, y₀, _, hx₀, _⟩
  · exact h
  · exact absurd ⟨x₀, hx₀.symm⟩ hx

/-- `max : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, vertexwise the larger of the two values.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
def maxΔ : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app n := ↾fun (p : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj n) =>
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => max ((stdSimplex.objEquiv p.1).toOrderHom i) ((stdSimplex.objEquiv p.2).toOrderHom i),
      fun _ _ hij => max_le_max ((stdSimplex.objEquiv p.1).toOrderHom.monotone hij)
        ((stdSimplex.objEquiv p.2).toOrderHom.monotone hij)⟩)
  naturality _ _ _ := rfl

/-- `max(t, 0) = t`.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem maxΔ_zero_right :
    lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫ maxΔ = 𝟙 _ := by
  ext n p
  apply stdSimplex.objEquiv.injective
  ext i
  change ((max ((stdSimplex.objEquiv p : n.unop ⟶ ⦋1⦌).toOrderHom i) 0 : Fin 2) : ℕ) =
    ((stdSimplex.objEquiv p : n.unop ⟶ ⦋1⦌).toOrderHom i : ℕ)
  generalize (stdSimplex.objEquiv p : n.unop ⟶ ⦋1⦌).toOrderHom i = x
  fin_cases x <;> rfl

/-- `max(t, 1) = 1`.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem maxΔ_one_right :
    lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.{u}.symm 1)) ≫ maxΔ =
      const (stdSimplex.obj₀Equiv.{u}.symm 1) := by
  ext n p
  apply stdSimplex.objEquiv.injective
  ext i
  change ((max ((stdSimplex.objEquiv p : n.unop ⟶ ⦋1⦌).toOrderHom i) 1 : Fin 2) : ℕ) =
    ((1 : Fin 2) : ℕ)
  generalize (stdSimplex.objEquiv p : n.unop ⟶ ⦋1⦌).toOrderHom i = x
  fin_cases x <;> rfl

/-- `max(1, u) = 1`.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem maxΔ_one_left :
    lift (const (stdSimplex.obj₀Equiv.{u}.symm 1)) (𝟙 Δ[1]) ≫ maxΔ =
      const (stdSimplex.obj₀Equiv.{u}.symm 1) := by
  ext n p
  apply stdSimplex.objEquiv.injective
  ext i
  change ((max 1 ((stdSimplex.objEquiv p : n.unop ⟶ ⦋1⦌).toOrderHom i) : Fin 2) : ℕ) =
    ((1 : Fin 2) : ℕ)
  generalize (stdSimplex.objEquiv p : n.unop ⟶ ⦋1⦌).toOrderHom i = x
  fin_cases x <;> rfl

/-- The contraction `(a, t, u) ↦ (a, max(t, u))` of the cylinder `A ⊗ Δ[1]` onto its end
`t = 1`.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
def cylMax (A : SSet.{u}) : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ A ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ maxΔ)

/-- At `u = 0` the contraction is the identity.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem cylMax_ι₀ (A : SSet.{u}) : SSet.ι₀ ≫ cylMax A = 𝟙 _ := by
  have e : (SSet.ι₀ : A ⊗ Δ[1] ⟶ _) ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) =
      snd _ _ ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.{u}.symm 0)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp [cylMax]
  · rw [Category.assoc, cylMax, lift_snd, ← Category.assoc, e, Category.assoc, maxΔ_zero_right]
    simp

/-- At `u = 1` the contraction is the end `t = 1`.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem cylMax_ι₁ (A : SSet.{u}) : SSet.ι₁ ≫ cylMax A = fst _ _ ≫ SSet.ι₁ := by
  have e : (SSet.ι₁ : A ⊗ Δ[1] ⟶ _) ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) =
      snd _ _ ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.{u}.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp [cylMax]
  · rw [Category.assoc, cylMax, lift_snd, ← Category.assoc, e, Category.assoc, maxΔ_one_right]
    simp

/-- On the end `t = 1` the contraction stays there.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem whiskerRight_ι₁_cylMax (A : SSet.{u}) :
    SSet.ι₁ ▷ Δ[1] ≫ cylMax A = fst _ _ ≫ SSet.ι₁ := by
  have e : (SSet.ι₁ : A ⟶ _) ▷ Δ[1] ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) =
      snd _ _ ≫ lift (const (stdSimplex.obj₀Equiv.{u}.symm 1)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp [cylMax]
  · rw [Category.assoc, cylMax, lift_snd, ← Category.assoc, e, Category.assoc, maxΔ_one_left]
    simp

/-- In the mapping cylinder `M = (A ⊗ Δ[1]) ⊔_A R` of `j : A ⟶ R` (glued along the end
`t = 1`), the other end `A ⟶ M` is a monomorphism.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem mono_cylinder_end {A R M : SSet.{u}} {j : A ⟶ R} {inl : A ⊗ Δ[1] ⟶ M} {inr : R ⟶ M}
    (hk : IsPushout SSet.ι₁ j inl inr) : Mono (SSet.ι₀ ≫ inl) := by
  have : ∀ n, Mono ((SSet.ι₀ ≫ inl).app n) := by
    intro n
    rw [mono_iff_injective]
    intro x y hxy
    have hkn := ((evaluation _ _).obj n).map_isPushout hk
    have ht : Function.Injective ((SSet.ι₁ : A ⟶ _).app n) := fun a b hab => congrArg Prod.fst hab
    have hx : (SSet.ι₀ : A ⟶ _).app n x ∉ Set.range ((SSet.ι₁ : A ⟶ _).app n) := by
      rintro ⟨z, hz⟩
      have h01 := congrArg (fun w : (A ⊗ Δ[1] : SSet.{u}).obj n =>
        ((stdSimplex.objEquiv w.2 : n.unop ⟶ ⦋1⦌).toOrderHom 0 : Fin 2)) hz
      have h10 : (1 : Fin 2) = 0 := h01
      exact absurd h10 (by decide)
    exact congrArg Prod.fst (types_inl_injective_off hkn ht hx hxy)
  exact NatTrans.mono_of_mono_app _

/-- In the mapping cylinder of a weak equivalence `j`, the end `A ⟶ M` is a weak
equivalence (`M` contracts onto `R` by `cylMax`, and `A ⟶ M` is a homotopy retract of `j`).

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem weakEquivalences_cylinder_end {A R M : SSet.{u}} {j : A ⟶ R} {inl : A ⊗ Δ[1] ⟶ M}
    {inr : R ⟶ M} (hk : IsPushout SSet.ι₁ j inl inr) (hj : SSet.weakEquivalences j) :
    SSet.weakEquivalences (SSet.ι₀ ≫ inl) := by
  obtain ⟨q, hq₁, hq₂⟩ : ∃ q : M ⟶ R, inl ≫ q = fst _ _ ≫ j ∧ inr ≫ q = 𝟙 _ :=
    ⟨hk.desc _ _ (by simp), hk.inl_desc _ _ _, hk.inr_desc _ _ _⟩
  have hk' := (tensorRight (Δ[1] : SSet.{u})).map_isPushout hk
  obtain ⟨D, hD₁, hD₂⟩ : ∃ D : M ⊗ Δ[1] ⟶ M,
      inl ▷ Δ[1] ≫ D = cylMax A ≫ inl ∧ inr ▷ Δ[1] ≫ D = fst _ _ ≫ inr :=
    ⟨hk'.desc (cylMax A ≫ inl) (fst _ _ ≫ inr) (by
      change SSet.ι₁ ▷ Δ[1] ≫ cylMax A ≫ inl = j ▷ Δ[1] ≫ fst _ _ ≫ inr
      rw [reassoc_of% (whiskerRight_ι₁_cylMax A), hk.w, whiskerRight_fst_assoc]),
      hk'.inl_desc _ _ _, hk'.inr_desc _ _ _⟩
  have D₀ : SSet.ι₀ ≫ D = 𝟙 M := hk.hom_ext
    (by rw [← SSet.ι₀_comp_assoc, hD₁, reassoc_of% (cylMax_ι₀ A)]; simp)
    (by rw [← SSet.ι₀_comp_assoc, hD₂, SSet.ι₀_fst_assoc]; simp)
  have D₁ : SSet.ι₁ ≫ D = q ≫ inr := hk.hom_ext
    (by rw [← SSet.ι₁_comp_assoc, hD₁, reassoc_of% (cylMax_ι₁ A), hk.w, reassoc_of% hq₁])
    (by rw [← SSet.ι₁_comp_assoc, hD₂, SSet.ι₁_fst_assoc, reassoc_of% hq₂])
  refine weakEquivalences_of_homotopyRetract (𝟙 A) (𝟙 A) q inr
    (by rw [Category.assoc, hq₁, SSet.ι₀_fst_assoc, Category.id_comp])
    ⟨homotopyMk inl (Category.id_comp _).symm hk.w⟩ ?_ ⟨homotopyMk D D₀ D₁⟩ hj
  rw [Category.comp_id]
  exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

/-- The end `t = 0` of the levelwise cylinder `X ⊗ Δ[1]` of a Δ-space.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
def cylι₀ (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{u}) where
  app _ := SSet.ι₀
  naturality _ _ θ := (SSet.ι₀_comp (X.map θ)).symm

/-- The end `t = 1` of the levelwise cylinder `X ⊗ Δ[1]` of a Δ-space.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
def cylι₁ (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{u}) where
  app _ := SSet.ι₁
  naturality _ _ θ := (SSet.ι₁_comp (X.map θ)).symm

/-- An injectively fibrant Δ-space `X` has, for every levelwise weak equivalence
`j : X ⟶ R`, a map `r : R ⟶ X` and a natural homotopy from `𝟙 X` to `j ≫ r` (extend `𝟙 X` along
the end of the mapping cylinder of `j`, a levelwise monomorphism and weak equivalence).

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem exists_homotopyInverse {X R : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (j : X ⟶ R)
    (hj : SimplicialPresheaf.injectiveWeakEquivalences _ j)
    (hX : SimplicialPresheaf.injectiveFibrations _ (terminal.from X)) :
    ∃ (r : R ⟶ X) (h : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ X),
      (∀ k, SSet.ι₀ ≫ h.app k = 𝟙 _) ∧ ∀ k, SSet.ι₁ ≫ h.app k = j.app k ≫ r.app k := by
  have hP := IsPushout.of_hasPushout (cylι₁ X) j
  have hk : ∀ k, IsPushout (SSet.ι₁ : X.obj k ⟶ _) (j.app k)
      ((pushout.inl (cylι₁ X) j).app k) ((pushout.inr (cylι₁ X) j).app k) :=
    fun k => ((evaluation _ _).obj k).map_isPushout hP
  have hl : HasLiftingProperty (cylι₀ X ≫ pushout.inl (cylι₁ X) j) (terminal.from X) :=
    hX (cylι₀ X ≫ pushout.inl (cylι₁ X) j)
      ⟨fun k => mono_cylinder_end (hk k), fun k => weakEquivalences_cylinder_end (hk k) (hj k)⟩
  have sq : CommSq (𝟙 X) (cylι₀ X ≫ pushout.inl (cylι₁ X) j) (terminal.from X)
      (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  refine ⟨pushout.inr (cylι₁ X) j ≫ sq.lift, pushout.inl (cylι₁ X) j ≫ sq.lift,
    fun k => ?_, fun k => ?_⟩
  · have e := congrArg (fun φ => φ.app k) sq.fac_left
    simp only [NatTrans.comp_app, NatTrans.id_app] at e ⊢
    exact e
  · have e := congrArg (fun φ => φ.app k) (pushout.condition (f := cylι₁ X) (g := j))
    simp only [NatTrans.comp_app] at e ⊢
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ sq.lift.app k) e

/-- The map `X_a ×_{X_0} X_b ⟶ Y_a ×_{Y_0} Y_b` that a map `f : X ⟶ Y` induces.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
def segalPullbackMap {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) (a b : ℕ) :
    pullback (X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op) ⟶
      pullback (Y.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
        (Y.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op) :=
  pullback.map _ _ _ _ (f.app _) (f.app _) (f.app _) (f.naturality _) (f.naturality _)

/-- The first component of `segalPullbackMap f a b` is `f` at `[a]`.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
@[reassoc]
theorem segalPullbackMap_fst {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) (a b : ℕ) :
    segalPullbackMap f a b ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.app (op ⦋a⦌) := by
  rw [segalPullbackMap, pullback.map, pullback.lift_fst]

/-- The second component of `segalPullbackMap f a b` is `f` at `[b]`.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
@[reassoc]
theorem segalPullbackMap_snd {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) (a b : ℕ) :
    segalPullbackMap f a b ≫ pullback.snd _ _ = pullback.snd _ _ ≫ f.app (op ⦋b⦌) := by
  rw [segalPullbackMap, pullback.map, pullback.lift_snd]

/-- `segalPullbackMap` turns composites into composites.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem segalPullbackMap_comp {X Y Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a b : ℕ) :
    segalPullbackMap (f ≫ g) a b = segalPullbackMap f a b ≫ segalPullbackMap g a b := by
  apply pullback.hom_ext
  · rw [segalPullbackMap_fst, Category.assoc, segalPullbackMap_fst, segalPullbackMap_fst_assoc,
      NatTrans.comp_app]
  · rw [segalPullbackMap_snd, Category.assoc, segalPullbackMap_snd, segalPullbackMap_snd_assoc,
      NatTrans.comp_app]

/-- The Segal map `X_{a+b} ⟶ X_a ×_{X_0} X_b` is natural in the Δ-space.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem deltaSegalMap_naturality {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) (a b : ℕ) :
    SimplicialPresheaf.deltaSegalMap X a b ≫ segalPullbackMap f a b =
      f.app _ ≫ SimplicialPresheaf.deltaSegalMap Y a b := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, segalPullbackMap_fst, SimplicialPresheaf.deltaSegalMap,
      SimplicialPresheaf.deltaSegalMap, pullback.lift_fst_assoc, pullback.lift_fst,
      NatTrans.naturality]
  · rw [Category.assoc, Category.assoc, segalPullbackMap_snd, SimplicialPresheaf.deltaSegalMap,
      SimplicialPresheaf.deltaSegalMap, pullback.lift_snd_assoc, pullback.lift_snd,
      NatTrans.naturality]

/-- A natural homotopy from `𝟙 X` to `f` gives a homotopy from the identity to
`segalPullbackMap f a b` on `X_a ×_{X_0} X_b`.

See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
def segalPullbackHomotopy {X : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {f : X ⟶ X}
    (h : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ X) (h₀ : ∀ k, SSet.ι₀ ≫ h.app k = 𝟙 _)
    (h₁ : ∀ k, SSet.ι₁ ≫ h.app k = f.app k) (a b : ℕ) :
    SSet.Homotopy (𝟙 _) (segalPullbackMap f a b) :=
  homotopyMk (pullback.lift (pullback.fst _ _ ▷ Δ[1] ≫ h.app _)
    (pullback.snd _ _ ▷ Δ[1] ≫ h.app _) (by
      have n₁ : X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op ▷ Δ[1] ≫ h.app _ =
          h.app _ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op := h.naturality _
      have n₂ : X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op ▷ Δ[1] ≫ h.app _ =
          h.app _ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op := h.naturality _
      rw [Category.assoc, Category.assoc, ← n₁, ← n₂, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, pullback.condition]))
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, SSet.ι₀_comp_assoc, h₀, Category.comp_id,
          Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, SSet.ι₀_comp_assoc, h₀, Category.comp_id,
          Category.id_comp])
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, SSet.ι₁_comp_assoc, h₁, segalPullbackMap_fst]
      · rw [Category.assoc, pullback.lift_snd, SSet.ι₁_comp_assoc, h₁, segalPullbackMap_snd])

end GammaSegalSanity

end
