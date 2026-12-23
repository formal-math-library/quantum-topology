import Canon.Lemmas.ComparisonTheorems.InjectiveReplacement.Prism
import Canon.Lemmas.SSet.KanLifting
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance

/-!
# Prism families extend along acyclic monomorphisms

Let `i : A ⟶ B` be a monomorphism of diagrams of simplicial sets that is a weak equivalence at every
object, and let `F` be a diagram of Kan complexes. Every prism family from `A` to `F` is the
restriction of one from `B` to `F`: its map on a chain `j₀ ⟶ ⋯ ⟶ jₖ` is chosen by recursion on `k`.
On `A j₀ × Δ[k]` it is given, on `B j₀ × ∂Δ[k]` the faces of the chain determine it, and it extends
to `B j₀ × Δ[k]` since `F jₖ` is a Kan complex. Hence the diagram of prism families into `F` is
injectively fibrant.

## Main results

* `ComparisonTheorems.InjectiveReplacement.exists_precomp_eq`: prism families extend.
* `ComparisonTheorems.InjectiveReplacement.injectiveFibrations_replacement`: the diagram of prism families
  into a diagram of Kan complexes is injectively fibrant.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory

noncomputable section

namespace ComparisonTheorems.InjectiveReplacement

/-- Choices by recursion along a natural number: if a choice with the property `P` is possible
whenever the earlier choices have it, then all choices can be made with this property. -/
theorem exists_forall_of_step {α : Type*} (len : α → ℕ) {T : α → Type*} [∀ a, Nonempty (T a)]
    (P : ∀ a, (∀ b, len b < len a → T b) → T a → Prop)
    (step : ∀ a (prev : ∀ b, len b < len a → T b),
      (∀ b (h : len b < len a), P b (fun c hc => prev c (hc.trans h)) (prev b h)) →
        ∃ t, P a prev t) :
    ∃ f : ∀ a, T a, ∀ a, P a (fun b _ => f b) (f a) := by
  let f := (measure len).wf.fix fun a prev => Classical.epsilon (P a prev)
  refine ⟨f, fun a => ?_⟩
  induction a using (measure len).wf.induction with
  | _ a ih =>
    rw [show f a = Classical.epsilon (P a fun b _ => f b) from (measure len).wf.fix_eq _ a]
    exact Classical.epsilon_spec (step a (fun b _ => f b) ih)

variable {J : Type u} [SmallCategory J] {A B F : J ⥤ SSet.{u}}

open SimplicialPresheaf in
/-- At an object `j`, compatible maps from `A j × L` and `B j × K` to a Kan complex extend to
`B j × L`, for an acyclic monomorphism `A ⟶ B` and a monomorphism `K ⟶ L`. -/
theorem exists_extension_box (i : A ⟶ B) [Mono i]
    (hi : ∀ j, HigherCat.IsWeakEquivalence (i.app j)) (j : J) {K L Y : SSet.{u}}
    [SSet.KanComplex Y] (k : K ⟶ L) [Mono k] (f : A.obj j ⊗ L ⟶ Y) (g : B.obj j ⊗ K ⟶ Y)
    (h : A.obj j ◁ k ≫ f = i.app j ▷ K ≫ g) :
    ∃ t : B.obj j ⊗ L ⟶ Y, i.app j ▷ L ≫ t = f ∧ B.obj j ◁ k ≫ t = g := by
  let a := Functor.whiskerLeft A ((tensoringRight SSet.{u}).map k)
  let b := Functor.whiskerRight i (tensorRight K)
  have hp := (IsPushout.of_hasPushout a b).map ((evaluation J SSet.{u}).obj j)
  have := mono_box i k
  obtain ⟨t, ht⟩ := SSet.KanHomotopy.exists_extension_of_weakEquivalences ((box i k).app j)
    ((weakEquivalences_iff_isWeakEquivalence _).2 (isWeakEquivalence_box_app hi k j))
    (hp.desc f g h)
  have hl : (pushout.inl a b).app j ≫ (box i k).app j = i.app j ▷ L := by
    rw [← NatTrans.comp_app, box, pushout.inl_desc]
    rfl
  have hr : (pushout.inr a b).app j ≫ (box i k).app j = B.obj j ◁ k := by
    rw [← NatTrans.comp_app, box, pushout.inr_desc]
    rfl
  refine ⟨t, ?_, ?_⟩
  · rw [← hl, Category.assoc, ht]
    exact hp.inl_desc f g h
  · rw [← hr, Category.assoc, ht]
    exact hp.inr_desc f g h

variable (B F) in
/-- The values of a prism family on the chains of one shape, without conditions. -/
abbrev Cells (K : SimplexCategory) : Type u :=
  ∀ (c : ComposableArrows J K.len) (L : SimplexCategory) (_ : L ⟶ K),
    (B.obj c.left).obj (op L) → (F.obj c.right).obj (op L)

/-- The value that a face `θ` of a chain prescribes on this chain. -/
def faceValue {K K' : SimplexCategory} (t : Cells B F K') (θ : K' ⟶ K)
    (c : ComposableArrows J K.len) {L : SimplexCategory} (τ : L ⟶ K')
    (b : (B.obj c.left).obj (op L)) : (F.obj c.right).obj (op L) :=
  (F.map (rightMap θ c)).app (op L) (t (restrict θ c) L τ ((B.map (leftMap θ c)).app (op L) b))

/-- The value that a face of a face prescribes. -/
theorem faceValue_faceValue {K K' K'' L : SimplexCategory} (t : Cells B F K'') (κ : K'' ⟶ K')
    (θ : K' ⟶ K) (c : ComposableArrows J K.len) (τ : L ⟶ K'') (b : (B.obj c.left).obj (op L)) :
    (F.map (rightMap θ c)).app (op L)
      (faceValue t κ (restrict θ c) τ ((B.map (leftMap θ c)).app (op L) b)) =
    faceValue t (κ ≫ θ) c τ b := by
  have hF : F.map (rightMap κ (restrict θ c)) ≫ F.map (rightMap θ c) =
      F.map (rightMap (κ ≫ θ) c) := by
    rw [← F.map_comp]
    exact congrArg F.map (c.map_comp _ _).symm
  have hB : B.map (leftMap θ c) ≫ B.map (leftMap κ (restrict θ c)) =
      B.map (leftMap (κ ≫ θ) c) := by
    rw [← B.map_comp]
    exact congrArg B.map (c.map_comp _ _).symm
  rw [faceValue, faceValue, ← hF, ← hB]
  rfl

/-- The conditions on the values `t` on the chains of shape `K`, relative to the values `prev` on
shorter chains, in a prism family from `B` that restricts to the family `φ` from `A`. -/
structure IsStep (i : A ⟶ B) (φ : Prism A F) (K : SimplexCategory)
    (prev : ∀ K' : SimplexCategory, K'.len < K.len → Cells B F K') (t : Cells B F K) : Prop where
  /-- The values on a chain are simplicial. -/
  map_apply (c : ComposableArrows J K.len) {L L' : SimplexCategory} (ρ : L' ⟶ L) (σ : L ⟶ K)
    (b : (B.obj c.left).obj (op L)) :
    (F.obj c.right).map ρ.op (t c L σ b) = t c L' (ρ ≫ σ) ((B.obj c.left).map ρ.op b)
  /-- On the simplices of `A` they are given. -/
  apply_app (c : ComposableArrows J K.len) {L : SimplexCategory} (σ : L ⟶ K)
    (a : (A.obj c.left).obj (op L)) :
    t c L σ ((i.app c.left).app (op L) a) = φ.val K c L σ a
  /-- On the boundary they are prescribed by the proper faces. -/
  apply_comp {K' : SimplexCategory} (h : K'.len < K.len) (θ : K' ⟶ K) [Mono θ]
    (c : ComposableArrows J K.len) {L : SimplexCategory} (τ : L ⟶ K')
    (b : (B.obj c.left).obj (op L)) :
    t c L (τ ≫ θ) b = faceValue (prev K' h) θ c τ b

/-- The map of a chain in a prism family. -/
def Prism.hom (φ : Prism A F) {K : SimplexCategory} (c : ComposableArrows J K.len) :
    A.obj c.left ⊗ (Δ[K.len] : SSet.{u}) ⟶ F.obj c.right where
  app L := ↾fun x => φ.val K c L.unop (SSet.stdSimplex.objEquiv x.2) x.1
  naturality _ _ ρ := ConcreteCategory.hom_ext _ _ fun x =>
    (φ.map_val c ρ.unop (SSet.stdSimplex.objEquiv x.2) x.1).symm

/-- The image of a simplex in the boundary is a proper face. -/
theorem image_len_lt {n : ℕ} {L : SimplexCategoryᵒᵖ} (s : (∂Δ[n] : SSet.{u}).obj L) :
    (image (SSet.stdSimplex.objEquiv s.1)).len < n := by
  let σ := SSet.stdSimplex.objEquiv s.1
  refine (SimplexCategory.len_le_of_mono (image.ι σ)).lt_of_ne fun h => s.2 ?_
  have := (SimplexCategory.isIso_iff_of_mono (image.ι σ)).2 h
  have : Epi σ := by
    rw [← image.fac σ]
    infer_instance
  exact SimplexCategory.epi_iff_surjective.1 this

section Step

variable {i : A ⟶ B} {φ : Prism A F} {K : SimplexCategory}
  {prev : ∀ K' : SimplexCategory, K'.len < K.len → Cells B F K'}
  (hprev : ∀ K' (h : K'.len < K.len),
    IsStep i φ K' (fun K'' h' => prev K'' (h'.trans h)) (prev K' h))

include hprev

/-- A face and a face of it prescribe the same value. -/
theorem faceValue_comp {K' K'' L : SimplexCategory} (h : K'.len < K.len) (κ : K'' ⟶ K') [Mono κ]
    (θ : K' ⟶ K) (c : ComposableArrows J K.len) (τ : L ⟶ K'') (b : (B.obj c.left).obj (op L)) :
    faceValue (prev K' h) θ c (τ ≫ κ) b =
      faceValue (prev K'' ((SimplexCategory.len_le_of_mono κ).trans_lt h)) (κ ≫ θ) c τ b := by
  obtain h' | h' := (SimplexCategory.len_le_of_mono κ).lt_or_eq
  · rw [← faceValue_faceValue, faceValue, (hprev K' h).apply_comp h' κ]
  · obtain rfl := SimplexCategory.ext h'
    obtain rfl := SimplexCategory.eq_id_of_mono κ
    rw [Category.comp_id, Category.id_comp]

/-- The values prescribed by a face are simplicial. -/
theorem map_faceValue {K' L L' : SimplexCategory} (h : K'.len < K.len) (θ : K' ⟶ K)
    (c : ComposableArrows J K.len) (ρ : L' ⟶ L) (τ : L ⟶ K') (b : (B.obj c.left).obj (op L)) :
    (F.obj c.right).map ρ.op (faceValue (prev K' h) θ c τ b) =
      faceValue (prev K' h) θ c (ρ ≫ τ) ((B.obj c.left).map ρ.op b) := by
  rw [faceValue, faceValue, ← NatTrans.naturality_apply, (hprev K' h).map_apply,
    NatTrans.naturality_apply]

/-- On the simplices of `A` a face prescribes the given value. -/
theorem faceValue_app {K' L : SimplexCategory} (h : K'.len < K.len) (θ : K' ⟶ K) [Mono θ]
    (c : ComposableArrows J K.len) (τ : L ⟶ K') (a : (A.obj c.left).obj (op L)) :
    faceValue (prev K' h) θ c τ ((i.app c.left).app (op L) a) = φ.val K c L (τ ≫ θ) a := by
  rw [faceValue, φ.restrict_val, ← (hprev K' h).apply_app]
  refine congrArg _ (congrArg _ ?_)
  exact (congrArg (fun g => g.app (op L) a) (i.naturality (leftMap θ c))).symm

/-- Every face that contains a simplex prescribes the same value as the smallest one. -/
theorem faceValue_eq_image {K' L : SimplexCategory} (h : K'.len < K.len) (θ : K' ⟶ K) [Mono θ]
    (c : ComposableArrows J K.len) (τ : L ⟶ K') (b : (B.obj c.left).obj (op L)) (σ : L ⟶ K)
    (hσ : (image σ).len < K.len) (hτ : τ ≫ θ = σ) :
    faceValue (prev K' h) θ c τ b =
      faceValue (prev (image σ) hσ) (image.ι σ) c (factorThruImage σ) b := by
  let M : MonoFactorisation σ := { I := K', m := θ, e := τ, fac := hτ }
  have h₁ : image.lift M ≫ θ = image.ι σ := image.lift_fac M
  have h₂ : factorThruImage σ ≫ image.lift M = τ := image.fac_lift M
  have : Mono (image.lift M) := by
    have : Mono (image.lift M ≫ θ) := h₁ ▸ inferInstance
    exact mono_of_mono _ θ
  rw [← h₂, faceValue_comp hprev, h₁]

/-- The map that the faces of a chain prescribe on the boundary. -/
def boundaryMap (c : ComposableArrows J K.len) :
    B.obj c.left ⊗ (∂Δ[K.len] : SSet.{u}) ⟶ F.obj c.right where
  app L := ↾fun x => faceValue (prev _ (image_len_lt x.2)) (image.ι _) c (factorThruImage _) x.1
  naturality L L' ρ := ConcreteCategory.hom_ext _ _ fun x => by
    refine Eq.trans ?_ (map_faceValue hprev _ _ c ρ.unop _ _).symm
    refine (faceValue_eq_image hprev _ _ c _ _ _ _ ?_).symm
    rw [Category.assoc, image.fac]
    rfl

/-- The values on the chains of the next shape can be chosen. -/
theorem exists_isStep [Mono i] (hi : ∀ j, HigherCat.IsWeakEquivalence (i.app j))
    (hF : ∀ j, SSet.KanComplex (F.obj j)) : ∃ t, IsStep i φ K prev t := by
  have (c : ComposableArrows J K.len) : ∃ t : B.obj c.left ⊗ Δ[K.len] ⟶ F.obj c.right,
      i.app c.left ▷ _ ≫ t = φ.hom c ∧ B.obj c.left ◁ ∂Δ[K.len].ι ≫ t = boundaryMap hprev c := by
    have := hF c.right
    refine exists_extension_box i hi c.left ∂Δ[K.len].ι (φ.hom c) (boundaryMap hprev c) ?_
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Eq.trans ?_ (faceValue_app hprev _ _ c _ _).symm
    rw [image.fac]
    rfl
  choose t ht₁ ht₂ using this
  refine ⟨fun c L σ b => (t c).app (op L) (b, SSet.stdSimplex.objEquiv.symm σ), ?_, ?_, ?_⟩
  · intro c L L' ρ σ b
    exact (congrArg (fun g => g (b, SSet.stdSimplex.objEquiv.symm σ)) ((t c).naturality ρ.op)).symm
  · intro c L σ a
    exact congrArg (fun g => g.app (op L) (a, SSet.stdSimplex.objEquiv.symm σ)) (ht₁ c)
  · intro K' h θ _ c L τ b
    have hs : SSet.stdSimplex.objEquiv.symm (τ ≫ θ) ∈
        (∂Δ[K.len] : (Δ[K.len] : SSet.{u}).Subcomplex).obj (op L) := by
      intro hs
      have : Epi (τ ≫ θ) := SimplexCategory.epi_iff_surjective.2 hs
      have := epi_of_epi τ θ
      exact absurd (SimplexCategory.len_le_of_epi θ) (not_le_of_gt h)
    refine (congrArg (fun g => g.app (op L) (b, ⟨_, hs⟩)) (ht₂ c)).trans ?_
    exact (faceValue_eq_image hprev h θ c τ b _ _ rfl).symm

end Step

/-- **Prism families into a diagram of Kan complexes extend** along a monomorphism that is a weak
equivalence at every object. -/
theorem exists_precomp_eq (i : A ⟶ B) [Mono i] (hi : ∀ j, HigherCat.IsWeakEquivalence (i.app j))
    (hF : ∀ j, SSet.KanComplex (F.obj j)) (φ : Prism A F) : ∃ ψ : Prism B F, ψ.precomp i = φ := by
  have (K : SimplexCategory) : Nonempty (Cells B F K) := by
    have (c : ComposableArrows J K.len) : Nonempty (B.obj c.left ⟶ F.obj c.right) := by
      have := hF c.right
      obtain ⟨l, -⟩ := SSet.KanHomotopy.exists_extension_of_weakEquivalences (i.app c.left)
        ((SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).2 (hi _))
        (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
          φ.hom c)
      exact ⟨l⟩
    exact ⟨fun c L _ b => (this c).some.app (op L) b⟩
  obtain ⟨f, hf⟩ := exists_forall_of_step SimplexCategory.len (T := Cells B F) (IsStep i φ)
    fun K prev hprev => exists_isStep hprev hi hF
  refine ⟨{ val := f, map_val := fun {K _ _} c => (hf K).map_apply c, restrict_val := ?_ }, ?_⟩
  · intro K K' L θ _ c τ b
    obtain h | h := (SimplexCategory.len_le_of_mono θ).lt_or_eq
    · exact (hf K).apply_comp h θ c τ b
    · obtain rfl := SimplexCategory.ext h
      obtain rfl := SimplexCategory.eq_id_of_mono θ
      have hF : F.map (rightMap (𝟙 _) c) = 𝟙 _ := (congrArg F.map (c.map_id _)).trans (F.map_id _)
      have hB : B.map (leftMap (𝟙 _) c) = 𝟙 _ := (congrArg B.map (c.map_id _)).trans (B.map_id _)
      rw [Category.comp_id, hF, hB]
      rfl
  · exact Prism.ext fun K c L σ a => (hf K).apply_app c σ a

/-- **The diagram of prism families into a diagram of Kan complexes is injectively fibrant.** -/
theorem injectiveFibrations_replacement (hF : ∀ j, SSet.KanComplex (F.obj j)) :
    SimplicialPresheaf.injectiveFibrations J (terminal.from (replacement F)) := by
  intro A B i hi
  have hmono (j : J) : Mono (i.app j) := hi.1 j
  have : Mono i := NatTrans.mono_of_mono_app i
  refine ⟨fun {f g} _ => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_precomp_eq i
    (fun j => (SimplicialPresheaf.weakEquivalences_iff_isWeakEquivalence _).1 (hi.2 j)) hF
    (Prism.ofHom f)
  exact ⟨⟨{ l := ψ.transpose
            fac_left := by rw [Prism.comp_transpose, hψ, Prism.transpose_ofHom]
            fac_right := terminal.hom_ext _ _ }⟩⟩

end ComparisonTheorems.InjectiveReplacement
