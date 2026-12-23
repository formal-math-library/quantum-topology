import Canon.AlgebraicTopology.Quasicategory.ObjectClassifier
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Canon.AlgebraicTopology.Quasicategory.Cocartesian

namespace SSet

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplexCategory

open ObjectClassifier

/-- `Δ⁰` has exactly one simplex in each degree. -/
instance ObjectClassifier.subsingleton_stdSimplex_zero_obj (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{u}).obj k) :=
  ⟨fun _ _ ↦ stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext' _ _
    (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))⟩

/-- The identity family `Δⁿ → Δⁿ`, with chosen pullbacks `Δᵐ → Δᵐ`: an `n`-simplex of `U`. -/
def pointFamily (n : SimplexCategory) : Simplex.{v} n where
  fam {m} _ := Δ[m]
  hom _ := 𝟙 _
  cmp h _ := SSet.stdSimplex.map (mkHom h)
  isPullback _ _ := IsPullback.id_vert _
  cmp_id {m} _ := SSet.stdSimplex.map_id ⦋m⦌
  cmp_comp h' h _ := (SSet.stdSimplex.map_comp (mkHom h') (mkHom h)).symm

/-- The identity family pointed by the identity sections. -/
def pointedPointFamily (n : SimplexCategory) : PointedSimplex.{v} n where
  toSimplex := pointFamily n
  sec _ := 𝟙 _
  sec_hom _ := by simp [pointFamily]
  sec_cmp _ _ := by simp [pointFamily]

/-- The trivial-bundle square `F × A → F × B` over `g : A → B` is Cartesian. -/
theorem ObjectClassifier.isPullback_whiskerLeft_snd {C : Type*} [Category C]
    [CartesianMonoidalCategory C] (F : C) {A B : C} (g : A ⟶ B) :
    IsPullback (F ◁ g) (snd F A) (snd F B) g :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (whiskerLeft_snd F g)
    (fun s ↦ lift (s.fst ≫ fst _ _) s.snd)
    (fun s ↦ CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [s.condition]))
    (fun s ↦ lift_snd _ _)
    (fun s m h₁ h₂ ↦
      CartesianMonoidalCategory.hom_ext _ _ (by simp [← h₁]) (by simpa using h₂)))

/-- The trivial family `F × Δⁿ → Δⁿ` with fibre a `U`-small `F`, with chosen pullbacks
`F × Δᵐ → Δᵐ`: an `n`-simplex of `U`. -/
def trivialFamily (F : SSet.{v}) (n : SimplexCategory) : Simplex.{v} n where
  fam {m} _ := F ⊗ Δ[m]
  hom _ := snd _ _
  cmp h _ := F ◁ SSet.stdSimplex.map (mkHom h)
  isPullback h _ := ObjectClassifier.isPullback_whiskerLeft_snd F _
  cmp_id {m} _ := by
    rw [show SSet.stdSimplex.map (mkHom OrderHom.id) = 𝟙 Δ[m] from SSet.stdSimplex.map_id ⦋m⦌,
      MonoidalCategory.whiskerLeft_id]
  cmp_comp h' h _ := by
    rw [← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (F ◁ ·) (SSet.stdSimplex.map_comp (mkHom h') (mkHom h)).symm

/-- The trivial family `F × Δⁿ → Δⁿ` pointed by the constant section at a vertex `x` of `F`. -/
def trivialPointedFamily (F : SSet.{v}) (x : Δ[0] ⟶ F) (n : SimplexCategory) :
    PointedSimplex.{v} n where
  toSimplex := trivialFamily F n
  sec _ := lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ x) (𝟙 _)
  sec_hom _ := lift_snd _ _
  sec_cmp h _ := by
    simp only [trivialFamily, lift_whiskerLeft, comp_lift, Category.comp_id, Category.id_comp]
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.stdSimplex.map (mkHom h) ≫ _) (SSet.stdSimplex.isTerminalObj₀.from _)]

/-- The trivial interval bundle `Δ¹ × Δ¹ → Δ¹`, a `1`-simplex of `U` whose fibre is `Δ¹`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.2.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §3.8 (W
and W-bar, with A = Δ). -/
def intervalBundle : Simplex.{v} ⦋1⦌ := trivialFamily Δ[1] ⦋1⦌

/-- The trivial interval bundle `Δ¹ × Δ¹ → Δ¹` pointed by the section at the vertex `0` of the
fibre, a `1`-simplex of `U•`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.2.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §3.8 (W
and W-bar, with A = Δ). -/
def pointedIntervalBundle : PointedSimplex.{v} ⦋1⦌ :=
  trivialPointedFamily Δ[1] (SSet.stdSimplex.map (SimplexCategory.δ 1)) ⦋1⦌

/-- The constant map `Y → U` at the identity families. -/
def pointMap (Y : SSet.{v + 1}) : Y ⟶ objectClassifier.{v} where
  app n := TypeCat.ofHom fun _ ↦ pointFamily n.unop
  naturality _ _ _ := by ext; rfl

/-- The constant map `Y → U•` at the pointed identity families. -/
def pointedPointMap (Y : SSet.{v + 1}) : Y ⟶ pointedObjectClassifier.{v} where
  app n := TypeCat.ofHom fun _ ↦ pointedPointFamily n.unop
  naturality _ _ _ := by ext; rfl

/-- The empty simplicial set, as the empty subcomplex of `Δ⁰`. -/
abbrev emptySub : (Δ[0] : SSet.{v + 1}).Subcomplex := ⊥

theorem not_quasicategory_horn₂₁ : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  refine (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, ?_⟩)
  exact hv j

/-- The empty `U`-small simplicial set, as the empty subcomplex of `Δ⁰`. -/
abbrev emptyFibre : SSet.{v} := ((⊥ : (Δ[0] : SSet.{v}).Subcomplex) : SSet.{v})

/-- The trivial family with empty fibre `∅ × Δ⁰ → Δ⁰` has no pointing. -/
theorem ObjectClassifier.toSimplex_ne_trivialFamily_empty (τ : PointedSimplex.{v} ⦋0⦌) :
    τ.toSimplex ≠ trivialFamily emptyFibre.{v} ⦋0⦌ := by
  obtain ⟨σ, s, -, -⟩ := τ
  intro h
  dsimp only at h
  subst h
  exact ((s OrderHom.id).app _ (yonedaEquiv (𝟙 _))).1.2

/-- `Δ⁰` is a quasi-category: every horn fills, `Δ⁰` being terminal. -/
instance ObjectClassifier.quasicategory_stdSimplex_zero : (Δ[0] : SSet.{u}).Quasicategory :=
  ⟨fun _ _ _ _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

/-- The twisted diagonal of `Δ⁰` is an isomorphism: every level of its source and target is a
point. -/
instance ObjectClassifier.isIso_twistedDiagonal_stdSimplex_zero :
    IsIso (Δ[0] : SSet.{u}).twistedDiagonal := by
  have (k : SimplexCategoryᵒᵖ) : IsIso ((Δ[0] : SSet.{u}).twistedDiagonal.app k) :=
    (isIso_iff_bijective _).2 ⟨fun a b _ ↦ Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj _) a b,
      fun _ ↦ ⟨stdSimplex.const 0 0 _,
        Prod.ext (Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj _) _ _)
          (Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj _) _ _)⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- A homotopy `f ≃ g` precomposed with `e` is a homotopy `e ≫ f ≃ e ≫ g`. -/
noncomputable def ObjectClassifier.homotopyPrecomp {X' X Y : SSet.{u}} (e : X' ⟶ X)
    {f g : X ⟶ Y} (H : Homotopy f g) : Homotopy (e ≫ f) (e ≫ g) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm e)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem ObjectClassifier.isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact Relation.EqvGen.refl _
  · have key : ∀ a b : X ⟶ K, Relation.EqvGen (fun a b : X ⟶ K => Nonempty (Homotopy a b)) a b →
        Relation.EqvGen (fun a b : Y ⟶ K => Nonempty (Homotopy a b)) (inv f ≫ a) (inv f ≫ b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact .rel _ _ ⟨homotopyPrecomp (inv f) hab.some⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

/-- A simplicial functor equal to the identity acts as the identity on mapping spaces. -/
theorem ObjectClassifier.map_eqToHom_of_eq_id {C : Type u} [EnrichedCategory SSet.{u} C]
    (F : EnrichedFunctor SSet.{u} C C) (hF : F = EnrichedFunctor.id SSet.{u} C) (a b : C) (h) :
    F.map a b ≫ eqToHom h = 𝟙 _ := by
  subst hF; exact Category.comp_id _

/-- A simplicial functor commutes with the transport of mapping spaces along equalities. -/
theorem ObjectClassifier.eqToHom_map {C D : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D) {a a' b b' : C}
    (ha : a = a') (hb : b = b') (h h') :
    eqToHom h ≫ F.map a' b' = F.map a b ≫ eqToHom h' := by
  subst ha hb; simp

/-- A simplicial functor with a two-sided inverse is a Dwyer–Kan equivalence. -/
theorem ObjectClassifier.isDwyerKanEquivalence_of_inverse {C D : Type u}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D)
    (G : EnrichedFunctor SSet.{u} D C) (hFG : F.comp SSet.{u} G = EnrichedFunctor.id SSet.{u} C)
    (hGF : G.comp SSet.{u} F = EnrichedFunctor.id SSet.{u} D) : F.IsDwyerKanEquivalence where
  essSurj := ⟨fun y => ⟨G.obj y, ⟨eqToIso (C := SimplicialCategory.HomotopyCategory D)
    (congrArg (fun H : EnrichedFunctor SSet.{u} D D => H.obj y) hGF)⟩⟩⟩
  isWeakEquivalence x y := by
    have hx : G.obj (F.obj x) = x := congrArg (fun H : EnrichedFunctor SSet.{u} C C => H.obj x) hFG
    have hy : G.obj (F.obj y) = y := congrArg (fun H : EnrichedFunctor SSet.{u} C C => H.obj y) hFG
    have h₁ : (G.obj (F.obj x) ⟶[SSet.{u}] G.obj (F.obj y)) = (x ⟶[SSet.{u}] y) := by rw [hx, hy]
    have h₂ : (F.obj (G.obj (F.obj x)) ⟶[SSet.{u}] F.obj (G.obj (F.obj y))) =
        (F.obj x ⟶[SSet.{u}] F.obj y) := by rw [hx, hy]
    have : IsIso (F.map x y) := ⟨G.map _ _ ≫ eqToHom h₁,
      map_eqToHom_of_eq_id _ hFG x y h₁, by
        rw [Category.assoc, eqToHom_map F hx hy h₁ h₂, ← Category.assoc]
        exact map_eqToHom_of_eq_id _ hGF _ _ h₂⟩
    exact isWeakEquivalence_of_isIso _

/-- `C[𝟙] ∘ C[𝟙] = 𝟙` between any two rigidifications of the same simplicial set. -/
theorem ObjectClassifier.rigidification_map_id_comp {X : SSet.{u}} (R S : Rigidification X) :
    (Rigidification.map (𝟙 X) R S).comp SSet.{u} (Rigidification.map (𝟙 X) S R) =
      EnrichedFunctor.id SSet.{u} R.carrier :=
  (R.uniq R.unit _ fun n σ => by
    change EnrichedFunctor.comp SSet.{u} (EnrichedFunctor.comp SSet.{u} (R.unit.app n σ)
      (R.desc (𝟙 X ≫ S.unit))) (Rigidification.map (𝟙 X) S R) = _
    rw [R.fac]
    exact S.fac _ n σ).trans
  (R.uniq R.unit _ fun _ _ => rfl).symm

/-- Identities are weak categorical equivalences, for every pair of rigidifications. -/
theorem ObjectClassifier.isWeakCategoricalEquivalence_id (X : SSet.{u}) :
    IsWeakCategoricalEquivalence (𝟙 X) :=
  isDwyerKanEquivalence_of_inverse _ (Rigidification.map (𝟙 X) _ _)
    (rigidification_map_id_comp _ _) (rigidification_map_id_comp _ _)

/-- A vertex `x` of the total space of an `n`-simplex of `U` lying over the vertex `i` of `Δⁿ`
gives a vertex of the chosen pullback along `i : Δ⁰ → Δⁿ`: the fibre over `i` is inhabited.
Catalogue: ht-con-object-classifier. -/
theorem fibre_nonempty {n : ℕ} (σ : Simplex.{v} ⦋n⦌) (i : Fin (n + 1))
    (x : Δ[0] ⟶ σ.fam OrderHom.id)
    (hx : x ≫ σ.hom OrderHom.id = SSet.stdSimplex.map (mkHom (OrderHom.const (Fin 1) i))) :
    Nonempty (Δ[0] ⟶ σ.fam (OrderHom.const (Fin 1) i)) :=
  ⟨(σ.isPullback (OrderHom.const (Fin 1) i) OrderHom.id).lift x (𝟙 _)
    (by rw [hx, Category.id_comp])⟩

/-- If the total space of an `n`-simplex of `U` has no vertex, no chosen pullback has one.
Catalogue: ht-con-object-classifier. -/
theorem fam_isEmpty {n : SimplexCategory} (σ : Simplex.{v} n)
    (h : IsEmpty ((σ.fam OrderHom.id) _⦋0⦌)) {m : ℕ} (f : Fin (m + 1) →o Fin (n.len + 1)) :
    IsEmpty ((σ.fam f) _⦋0⦌) :=
  ⟨fun x ↦ h.false ((σ.cmp f OrderHom.id).app _ x)⟩

/-- The identity family `Δⁿ → Δⁿ` has exactly one pointing: the fibre of `π` over it is a point.
Catalogue: ht-con-pointed-object-classifier. -/
theorem pointing_pointFamily_unique (n : SimplexCategory) (τ : PointedSimplex.{v} n)
    (hτ : τ.toSimplex = pointFamily n) : τ = pointedPointFamily n := by
  obtain ⟨σ, s, hs, hc⟩ := τ
  dsimp only at hτ
  subst hτ
  have : @s = fun {m} _ ↦ 𝟙 (Δ[m] : SSet.{v}) := by
    funext m f
    exact (Category.comp_id _).symm.trans (hs f)
  subst this
  rfl

/-- The chosen sections of a pointed simplex are monomorphisms.
Catalogue: ht-con-pointed-object-classifier. -/
theorem mono_sec {n : SimplexCategory} (τ : PointedSimplex.{v} n) {m : ℕ}
    (f : Fin (m + 1) →o Fin (n.len + 1)) : Mono (τ.sec f) :=
  mono_of_mono_fac (τ.sec_hom f)

/-- A pointing of an `n`-simplex of `U` is determined by its section of the total space.
Catalogue: ht-con-pointed-object-classifier. -/
theorem PointedSimplex.ext_of_sec {n : SimplexCategory} (τ τ' : PointedSimplex.{v} n)
    (h : τ.toSimplex = τ'.toSimplex)
    (hs : τ.sec OrderHom.id ≫ eqToHom (congrArg (fun s : Simplex.{v} n ↦ s.fam OrderHom.id) h) =
      τ'.sec OrderHom.id) : τ = τ' := by
  obtain ⟨σ, s, hs₁, hc⟩ := τ
  obtain ⟨σ', s', hs₁', hc'⟩ := τ'
  dsimp only at h hs
  subst h
  simp only [eqToHom_refl, Category.comp_id] at hs
  have : @s = @s' := by
    funext m f
    exact (σ.isPullback f OrderHom.id).hom_ext
      ((hc f OrderHom.id).trans ((congrArg (SSet.stdSimplex.map (mkHom f) ≫ ·) hs).trans
        (hc' f OrderHom.id).symm))
      ((hs₁ f).trans (hs₁' f).symm)
  subst this
  rfl

/-- The identity family lies in `S`: identities are left fibrations.
Catalogue: ht-con-classifying-object-for-left-fibrations. -/
theorem pointFamily_mem (n : SimplexCategoryᵒᵖ) :
    (pointFamily.{v} n.unop) ∈ leftFibrationClassifier.{v}.obj n := by
  intro m f k i _
  change HasLiftingProperty _ (𝟙 (Δ[m] : SSet.{v}))
  infer_instance

/-- `S` excludes the vertex of `U` given by the trivial family `Λ[2, 1] × Δ⁰ → Δ⁰`: a left
fibration over `Δ⁰` fills the inner horns of its total space, and `Λ[2, 1]` is not a
quasi-category.
Catalogue: ht-con-classifying-object-for-left-fibrations. -/
theorem trivialFamily_horn_notMem :
    trivialFamily (Λ[2, 1] : SSet.{v}) ⦋0⦌ ∉ leftFibrationClassifier.{v}.obj (op ⦋0⦌) := by
  intro h
  have hL : IsLeftFibration (snd (Λ[2, 1] : SSet.{v}) Δ[0]) := h (m := 0) OrderHom.id
  refine not_quasicategory_horn₂₁ ⟨fun n i σ₀ _ hn ↦ ?_⟩
  have := hL (n + 1) i hn
  have sq : CommSq (lift σ₀ (stdSimplex.isTerminalObj₀.from _)) Λ[n + 2, i].ι
      (snd (Λ[2, 1] : SSet.{v}) Δ[0]) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨sq.lift ≫ fst _ _, by rw [← Category.assoc, sq.fac_left, lift_fst]⟩

/-- The trivial family with empty fibre `∅ × Δ⁰ → Δ⁰` lies in `S`: no horn maps to `∅`. -/
theorem trivialFamily_empty_mem :
    trivialFamily emptyFibre.{v} ⦋0⦌ ∈ leftFibrationClassifier.{v}.obj (op ⦋0⦌) := by
  intro m f n i _
  refine ⟨fun {t b} sq ↦ ?_⟩
  have hi : stdSimplex.const (n + 1) i (op ⦋0⦌) ∈ (Λ[n + 1, i] : Δ[n + 1].Subcomplex).obj _ := by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := by
      by_cases h : i = 0
      exacts [⟨1, h ▸ by simp⟩, ⟨0, Ne.symm h⟩]
    exact ⟨j, hj, fun ⟨_, hk⟩ ↦ hj hk.symm⟩
  exact ((t.app _ ⟨_, hi⟩).1.2).elim

/-- The vertex of `S` at the identity family `Δ⁰ → Δ⁰`. -/
def pointVertex : (leftFibrationClassifier.{v} : SSet.{v + 1}) _⦋0⦌ :=
  ⟨pointFamily ⦋0⦌, pointFamily_mem _⟩

/-- The fibre of `p^univ` over the vertex `Δ⁰ → Δ⁰` of `S` is a single point.
Catalogue: ht-con-universal-left-fibration. -/
theorem universalLeftFibration_fibre_pointVertex :
    ∃! x : (pullback pointedObjectClassifier.forget.{v} leftFibrationClassifier.{v}.ι) _⦋0⦌,
      universalLeftFibration.app _ x = pointVertex.{v} := by
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm (pointedPointFamily ⦋0⦌ :
      pointedObjectClassifier.{v} _⦋0⦌)) (yonedaEquiv.symm pointVertex)
      (yonedaEquiv.injective (by rw [yonedaEquiv_comp, yonedaEquiv_comp]; rfl))), ?_, ?_⟩
  · exact (yonedaEquiv_comp _ universalLeftFibration).symm.trans
      ((congrArg yonedaEquiv (pullback.lift_snd _ _ _)).trans (Equiv.apply_symm_apply _ _))
  · intro y hy
    have hτ : ((pullback.fst pointedObjectClassifier.forget.{v}
        leftFibrationClassifier.{v}.ι).app _ y : PointedSimplex.{v} ⦋0⦌).toSimplex =
          pointFamily ⦋0⦌ :=
      (congrArg (fun φ : _ ⟶ objectClassifier.{v} ↦ φ.app _ y) pullback.condition).trans
        (congrArg Subtype.val hy)
    have h₁ : yonedaEquiv.symm y ≫ pullback.fst _ _ =
        yonedaEquiv.symm (pointedPointFamily ⦋0⦌ : pointedObjectClassifier.{v} _⦋0⦌) :=
      yonedaEquiv.injective (by
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact (pointing_pointFamily_unique ⦋0⦌ _ hτ).trans (Equiv.apply_symm_apply _ _).symm)
    have h₂ : yonedaEquiv.symm y ≫ pullback.snd _ _ = yonedaEquiv.symm pointVertex.{v} :=
      yonedaEquiv.injective (by
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hy.trans (Equiv.apply_symm_apply _ _).symm)
    refine yonedaEquiv.symm.injective ?_
    rw [Equiv.symm_apply_apply]
    exact pullback.hom_ext (h₁.trans (pullback.lift_fst _ _ _).symm)
      (h₂.trans (pullback.lift_snd _ _ _).symm)

/-- The vertex `∅ × Δ⁰ → Δ⁰` of `S` has an empty fibre under `p^univ`: `p^univ` is not surjective
on vertices.
Catalogue: ht-con-universal-left-fibration. -/
theorem universalLeftFibration_fibre_empty
    (x : (pullback pointedObjectClassifier.forget.{v} leftFibrationClassifier.{v}.ι) _⦋0⦌) :
    universalLeftFibration.app _ x ≠
      ⟨trivialFamily emptyFibre.{v} ⦋0⦌, trivialFamily_empty_mem⟩ := fun hx ↦
  toSimplex_ne_trivialFamily_empty _
    ((congrArg (fun φ : _ ⟶ objectClassifier.{v} ↦ φ.app _ x) pullback.condition).trans
      (congrArg Subtype.val hx))

/-- `p^univ` is the base change of `π` along `S ⊆ U`.
Catalogue: ht-con-universal-left-fibration. -/
theorem universalLeftFibration_isPullback :
    IsPullback (pullback.fst _ _) universalLeftFibration.{v} pointedObjectClassifier.forget.{v}
      leftFibrationClassifier.{v}.ι :=
  IsPullback.of_hasPullback _ _

/-- Every vertex of `S•` lies over a vertex of `S` whose total space is a left fibration.
Catalogue: ht-con-universal-left-fibration. -/
theorem universalLeftFibration_app_isLeftFibration
    (x : (pullback pointedObjectClassifier.forget.{v} leftFibrationClassifier.{v}.ι) _⦋0⦌) :
    IsLeftFibration
      (Simplex.hom (show Simplex.{v} ⦋0⦌ from (universalLeftFibration.app _ x).1) OrderHom.id) := by
  generalize universalLeftFibration.app _ x = y
  obtain ⟨σ, hσ⟩ := y
  exact hσ OrderHom.id

/-- The constant map at the identity families classifies the identity of any `Y`.
Catalogue: ht-def-classifying-map. -/
theorem isClassifyingMap_pointMap (Y : SSet.{v + 1}) : IsClassifyingMap (pointMap Y) (𝟙 Y) := by
  refine ⟨pointedPointMap Y, IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by ext; rfl)
    (fun s ↦ s.snd) (fun s ↦ ?_) (fun s ↦ Category.comp_id _)
    (fun s m _ h ↦ (Category.comp_id m).symm.trans h))⟩
  ext n w
  have h := congrArg (fun φ : s.pt ⟶ objectClassifier.{v} ↦ φ.app n w) s.condition
  exact (pointing_pointFamily_unique n.unop (s.fst.app n w) h).symm

/-- The constant map `Δ⁰ → U` at the point does not classify `∅ → Δ⁰`: its pullback of `π` is
`Δ⁰`, not `∅`.
Catalogue: ht-def-classifying-map. -/
theorem not_isClassifyingMap_empty :
    ¬ IsClassifyingMap (pointMap (Δ[0] : SSet.{v + 1})) emptySub.{v}.ι := by
  rintro ⟨g, hg⟩
  have l := hg.lift (pointedPointMap _) (𝟙 _) (by ext; rfl)
  exact (l.app _ (yonedaEquiv (𝟙 _))).2

/-- Isomorphisms have `U`-small fibres.
Catalogue: ht-def-morphism-with-small-fibres. -/
theorem hasSmallFibres_of_isIso {X Y : SSet.{v + 1}} (f : X ⟶ Y) [IsIso f] :
    HasSmallFibres.{v} f := by
  obtain ⟨g, hg⟩ := isClassifyingMap_pointMap Y
  have := (IsPullback.of_vert_isIso ⟨rfl⟩ : IsPullback f f (𝟙 Y) (𝟙 Y)).paste_horiz hg
  rw [Category.id_comp] at this
  exact ⟨_, _, this⟩

/-- If `f : X → Δ⁰` has `U`-small fibres, the vertex set of `X` is `U`-small.
Catalogue: ht-def-morphism-with-small-fibres. -/
theorem small_vertices_of_hasSmallFibres {X : SSet.{v + 1}} (f : X ⟶ Δ[0])
    (hf : HasSmallFibres.{v} f) : Small.{v} (X _⦋0⦌) := by
  obtain ⟨F, g, hg⟩ := hf
  have hτ : ∀ x : X _⦋0⦌, PointedSimplex.toSimplex (g.app _ x) = F.app _ (yonedaEquiv (𝟙 _)) :=
    fun x ↦ by
      have := congrArg (fun φ : X ⟶ objectClassifier.{v} ↦ φ.app (op ⦋0⦌) x) hg.w
      change PointedSimplex.toSimplex (g.app _ x) = F.app _ (f.app _ x) at this
      rw [this, Subsingleton.elim (f.app _ x) (yonedaEquiv (𝟙 _))]
  let Φ : X _⦋0⦌ → (Δ[0] ⟶ Simplex.fam (show Simplex.{v} ⦋0⦌ from F.app _ (yonedaEquiv (𝟙 _)))
      OrderHom.id) := fun x ↦ PointedSimplex.sec (g.app _ x) OrderHom.id ≫
    eqToHom (congrArg (fun s : Simplex.{v} ⦋0⦌ ↦ s.fam OrderHom.id) (hτ x))
  refine small_of_injective (f := Φ) fun x x' hxx ↦ ?_
  have e : g.app _ x = g.app _ x' :=
    PointedSimplex.ext_of_sec _ _ ((hτ x).trans (hτ x').symm) (by
      have := congrArg (· ≫ eqToHom
        (congrArg (fun s : Simplex.{v} ⦋0⦌ ↦ s.fam OrderHom.id) (hτ x')).symm) hxx
      simpa [Φ] using this)
  have : yonedaEquiv.symm x = yonedaEquiv.symm x' := hg.hom_ext
    (yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e))
    (yonedaEquiv.injective (Subsingleton.elim _ _))
  exact yonedaEquiv.symm.injective this

/-- The identity of any simplicial set has `U`-small fibres.
Catalogue: ht-def-morphism-with-small-fibres. -/
theorem hasSmallFibres_id (Y : SSet.{v + 1}) : HasSmallFibres.{v} (𝟙 Y) :=
  ⟨_, isClassifyingMap_pointMap Y⟩

/-- `N(Type v) → Δ⁰` does not have `U`-small fibres: its fibre has a large vertex set.
Catalogue: ht-def-morphism-with-small-fibres. -/
theorem not_hasSmallFibres_nerve (f : nerve (Type v) ⟶ Δ[0]) : ¬ HasSmallFibres.{v} f :=
  fun h ↦ not_small_type.{v, v} (@small_of_injective _ _ (small_vertices_of_hasSmallFibres f h)
    (fun T : Type v ↦ (ComposableArrows.mk₀ T : (nerve (Type v)) _⦋0⦌))
    fun _ _ e ↦ congrArg (fun F : ComposableArrows (Type v) 0 ↦ F.obj 0) e)

/-- The nerve of a small category is a `U`-small ∞-category.
Catalogue: ht-def-u-small-category. -/
theorem isSmallCategory_nerve (C : Type v) [SmallCategory C] :
    IsSmallCategory.{v, v} (nerve C) :=
  ⟨inferInstance, fun _ ↦ inferInstance⟩

/-- The ∞-category of `U`-small types is not `U`-small: its objects form a large set.
Catalogue: ht-def-u-small-category. -/
theorem not_isSmallCategory_nerve_type : ¬ IsSmallCategory.{v, v + 1} (nerve (Type v)) :=
  fun h ↦ not_small_type.{v, v} (@small_of_injective _ _ (h.2 (op ⦋0⦌))
    (fun T : Type v ↦ (ComposableArrows.mk₀ T : (nerve (Type v)) _⦋0⦌))
    fun _ _ e ↦ congrArg (fun F : ComposableArrows (Type v) 0 ↦ F.obj 0) e)

/-- `Λ[2, 1]` is a `U`-small simplicial set but not a `U`-small ∞-category.
Catalogue: ht-def-u-small-category. -/
theorem not_isSmallCategory_horn : ¬ IsSmallCategory.{v, v} (Λ[2, 1] : SSet.{v}) :=
  fun h ↦ not_quasicategory_horn₂₁ h.1

/-- `Λ[2, 1]` is not a locally `U`-small ∞-category (it is not an ∞-category).
Catalogue: ht-def-locally-small-category. -/
theorem not_isLocallySmallCategory_horn :
    ¬ IsLocallySmallCategory.{v} (Λ[2, 1] : SSet.{v + 1}) :=
  fun h ↦ not_quasicategory_horn₂₁ h.1

/-- An ∞-category whose twisted diagonal is itself a left fibration with `U`-small fibres is
locally `U`-small.
Catalogue: ht-def-locally-small-category. -/
theorem isLocallySmallCategory_of_twistedDiagonal (A : SSet.{v + 1}) [A.Quasicategory]
    (hL : IsLeftFibration A.twistedDiagonal) (hS : HasSmallFibres.{v} A.twistedDiagonal) :
    A.IsLocallySmallCategory :=
  ⟨inferInstance, Over.mk A.twistedDiagonal, hL, hS, ⟨Iso.refl _⟩⟩

/-- `Δ⁰` is a locally `U`-small ∞-category: its twisted diagonal is an isomorphism, hence a left
fibration with `U`-small fibres.
Catalogue: ht-def-locally-small-category. -/
theorem isLocallySmallCategory_stdSimplex_zero :
    (Δ[0] : SSet.{v + 1}).IsLocallySmallCategory :=
  isLocallySmallCategory_of_twistedDiagonal _ (fun _ _ _ ↦ inferInstance)
    (hasSmallFibres_of_isIso _)

/-- A locally `U`-small ∞-category is a locally `U`-small simplicial set, through its identity.
Catalogue: ht-def-locally-u-small-simplicial-set. -/
theorem isLocallySmall_of_isLocallySmallCategory {A : SSet.{v + 1}}
    (h : A.IsLocallySmallCategory) : A.IsLocallySmall :=
  ⟨A, 𝟙 A, ObjectClassifier.isWeakCategoricalEquivalence_id A, h⟩

/-- `Δ⁰` is a locally `U`-small simplicial set.
Catalogue: ht-def-locally-u-small-simplicial-set. -/
theorem isLocallySmall_stdSimplex_zero : (Δ[0] : SSet.{v + 1}).IsLocallySmall :=
  isLocallySmall_of_isLocallySmallCategory isLocallySmallCategory_stdSimplex_zero

end SSet
