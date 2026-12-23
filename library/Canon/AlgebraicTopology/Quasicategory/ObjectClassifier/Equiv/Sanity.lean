import Canon.AlgebraicTopology.Quasicategory.ObjectClassifier.Equiv
import Canon.AlgebraicTopology.Quasicategory.Cocartesian

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

namespace SSet.ObjectClassifierEquivSanity

/-- The empty simplicial set. -/
def emptySSet : SSet.{u} where
  obj _ := PEmpty.{u + 1}
  map _ := TypeCat.ofHom fun x ↦ PEmpty.elim x
  map_id _ := by ext x; exact PEmpty.elim x
  map_comp _ _ := by ext x; exact PEmpty.elim x

/-- `∅` has no simplices. -/
theorem emptySSet_elim {n : SimplexCategoryᵒᵖ} (x : emptySSet.{u}.obj n) : False := PEmpty.elim x

/-- Two maps out of a simplicial set that maps to `∅` agree. -/
theorem hom_ext_of_toEmpty {P Z : SSet.{u}} (e : P ⟶ emptySSet.{u}) (g h : P ⟶ Z) : g = h := by
  ext n x
  exact (emptySSet_elim (e.app n x)).elim

/-- The map `∅ → Z`. -/
def emptySSet.desc (Z : SSet.{u}) : emptySSet.{u} ⟶ Z where
  app _ := TypeCat.ofHom fun x ↦ PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

/-- `∅` as an object over `A`. -/
def emptyOver (A : SSet.{u}) : Over A := Over.mk (emptySSet.desc A)

/-- A map between simplicial sets mapping to `∅` is a weak categorical equivalence. -/
theorem wce_of_toEmpty {P Q : SSet.{u}} (f : P ⟶ Q) (e : Q ⟶ emptySSet.{u}) :
    modelCategoryJoyal.weakCategoricalEquivalences f := fun Z _ ↦
  ⟨fun g ↦ ⟨e ≫ emptySSet.desc Z, by
      rw [hom_ext_of_toEmpty (f ≫ e) (f ≫ e ≫ emptySSet.desc Z) g]; exact .refl _⟩,
    fun b b' _ ↦ by rw [hom_ext_of_toEmpty e b b']; exact .refl _⟩

/-- A map between simplicial sets mapping to `∅` is a weak equivalence. -/
theorem isWeakEquivalence_of_toEmpty {P Q : SSet.{u}} (f : P ⟶ Q) (e : Q ⟶ emptySSet.{u}) :
    IsWeakEquivalence f := fun K _ ↦
  ⟨fun g ↦ ⟨e ≫ emptySSet.desc K, by
      rw [hom_ext_of_toEmpty (f ≫ e) (f ≫ e ≫ emptySSet.desc K) g]; exact .refl _⟩,
    fun h h' _ ↦ by rw [hom_ext_of_toEmpty e h h']; exact .refl _⟩

/-- An identity is a weak categorical equivalence. -/
theorem wce_id (P : SSet.{u}) : modelCategoryJoyal.weakCategoricalEquivalences (𝟙 P) := fun _ _ ↦
  ⟨fun g ↦ ⟨g, by rw [Category.id_comp]; exact .refl _⟩,
    fun b b' h ↦ by simpa only [Category.id_comp] using h⟩

/-- An identity is a weak equivalence. -/
theorem isWeakEquivalence_id (P : SSet.{u}) : IsWeakEquivalence (𝟙 P) := fun _ _ ↦
  ⟨fun g ↦ ⟨g, by rw [Category.id_comp]; exact .refl _⟩,
    fun b b' h ↦ by simpa only [Category.id_comp] using h⟩

/-- Two maps out of a simplicial set with no simplices agree. -/
theorem hom_ext_of_noSimplex {P Z : SSet.{u}} (h : ∀ n, P.obj n → False) (g g' : P ⟶ Z) :
    g = g' := by
  ext n x
  exact (h n x).elim

/-- The classifying object `S` of left fibrations. -/
abbrev classifierS : SSet.{v + 1} := leftFibrationClassifier.{v}

/-- A map of fibres `a^* X → a^* Y` over a vertex `a` of `A` gives a vertex of `Hom_A(X, Y)`
over `a`. (5.3.7 with `A' = Δ⁰`.) -/
theorem overInternalHom_vertex_of_fibreMap {A : SSet.{u}} {X Y : Over A} (a : Δ[0] ⟶ A)
    (φ : (Over.pullback a).obj X ⟶ (Over.pullback a).obj Y) :
    ∃ x : (overInternalHom X Y).left _⦋0⦌, (overInternalHom X Y).hom.app _ x = yonedaEquiv a :=
  ⟨yonedaEquiv (overInternalHom.transpose a φ).left,
    (yonedaEquiv_comp _ _).symm.trans (congrArg yonedaEquiv (Over.w _))⟩

/-- Degenerate case: `Hom_{Δ⁰}(∅, ∅)` has a vertex (`∅^∅` is a point, not empty). -/
theorem overInternalHom_empty_nonempty :
    Nonempty ((overInternalHom (emptyOver.{u} Δ[0]) (emptyOver Δ[0])).left _⦋0⦌) :=
  ⟨(overInternalHom_vertex_of_fibreMap (𝟙 _) (𝟙 _)).choose⟩

/-- The identity of any object over `A` is locally a weak categorical equivalence. -/
theorem isLocallyWeakCategoricalEquivalence_id {A : SSet.{u}} (X : Over A) :
    IsLocallyWeakCategoricalEquivalence (𝟙 X) := fun _ a ↦ by
  rw [CategoryTheory.Functor.map_id, Over.id_left]
  exact fun Z _ ↦ ⟨fun g ↦ ⟨g, by rw [Category.id_comp]; exact .refl _⟩,
    fun b b' h ↦ by simpa only [Category.id_comp] using h⟩

/-- Degenerate case: over the empty base every map is locally a weak categorical equivalence (there
is no `Δⁿ → ∅` to base-change along). -/
theorem isLocallyWeakCategoricalEquivalence_of_empty_base {X Y : Over emptySSet.{u}} (f : X ⟶ Y) :
    IsLocallyWeakCategoricalEquivalence f := fun n a ↦
  (emptySSet_elim (a.app _ (yonedaEquiv (𝟙 Δ[n])))).elim

/-- A vertex of the source of a pushout-product `f □ g`, from vertices of `A'` and `Y`. -/
theorem pp_vertex {A' B' X Y : SSet.{u}} (f : A' ⟶ B') (g : X ⟶ Y) (a : A' _⦋0⦌) (y : Y _⦋0⦌) :
    Nonempty ((Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f g).pt _⦋0⦌) :=
  ⟨(Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f g).inr.app _ (a, y)⟩

/-- Every generator of the categorical anodyne extensions has a vertex in its source. -/
theorem gen_vertex {A B : SSet.{u}} {s : A ⟶ B}
    (hs : anodyneGenerators (stdSimplex.δ 1 ≫ freeInversionInterval.edge)
      (stdSimplex.δ 0 ≫ freeInversionInterval.edge) innerHornInclusions s) :
    Nonempty (A _⦋0⦌) := by
  induction hs with
  | of s hs =>
    obtain ⟨i, h0, hn⟩ := hs
    have hx : (stdSimplex.obj₀Equiv.symm 0 : (Δ[_] : SSet.{u}) _⦋0⦌) ∈ (horn.{u} _ i).obj _ :=
      (mem_horn_iff_notMem_range _ i).2 ⟨Fin.last _, (ne_of_lt hn).symm, fun ⟨z, hz⟩ ↦ by
        have : (0 : Fin _) = Fin.last _ := hz
        exact absurd this Fin.last_pos.ne⟩
    exact ⟨⟨_, hx⟩⟩
  | end₀ n => exact pp_vertex _ _ (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 0)
  | end₁ n => exact pp_vertex _ _ (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 0)
  | cylinder s hs ih =>
    obtain ⟨a⟩ := ih
    exact pp_vertex _ _ ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]).app _
      (stdSimplex.obj₀Equiv.symm 0)) (s.app _ a)

/-- `∅` is fibrant for the categorical anodyne extensions (an ∞-category). -/
theorem empty_fibrant : categoricalAnodyneExtensions.rlp (terminal.from emptySSet.{u}) := by
  rw [categoricalAnodyneExtensions, intervalAnodyneExtensions, MorphismProperty.rlp_llp_rlp]
  intro A B s hs
  obtain ⟨a⟩ := gen_vertex hs
  exact ⟨fun {t _} _ ↦ (emptySSet_elim (t.app _ a)).elim⟩

/-- A map from a simplicial set mapping to `∅` to one with a vertex is not a weak
categorical equivalence (test object `Z = ∅`). -/
theorem not_wce_of {P Q : SSet.{u}} (f : P ⟶ Q) (e : P ⟶ emptySSet.{u}) (q : Q _⦋0⦌) :
    ¬ modelCategoryJoyal.weakCategoricalEquivalences f := fun h ↦ by
  obtain ⟨b, -⟩ := (h emptySSet empty_fibrant).1 e
  exact emptySSet_elim (b.app _ q)

/-- Exclusion: the map `∅ → Δ⁰` over `Δ⁰` is not locally a weak categorical equivalence (its base
change along `𝟙 : Δ⁰ → Δ⁰` goes from an empty simplicial set to one with a vertex). -/
theorem not_isLocallyWeakCategoricalEquivalence_empty_point :
    ¬ IsLocallyWeakCategoricalEquivalence
      (Over.homMk (emptySSet.desc Δ[0]) (hom_ext_of_toEmpty (𝟙 _) _ _) :
        emptyOver.{u} Δ[0] ⟶ Over.mk (𝟙 Δ[0])) := fun h ↦
  not_wce_of _ (pullback.fst _ _) (yonedaEquiv (pullback.lift (𝟙 Δ[0]) (𝟙 Δ[0]) rfl)) (h 0 (𝟙 _))

/-- Degenerate case: every simplex of `Hom_{Δ⁰}(∅, ∅)` lies in `Eq_{Δ⁰}(∅, ∅)`. -/
theorem fibrewiseEquivalenceSubcomplex_empty :
    fiberwiseEquivalenceSubcomplex (emptyOver.{u} Δ[0]) (emptyOver Δ[0]) = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ _ ↦ wce_of_toEmpty _ (pullback.snd _ _)

/-- The map `c^* X → X ×_A X` over `X` adjoint to the identity of `c^* X` is diagonal. -/
theorem transpose_id_diag {A K : SSet.{u}} (c : K ⟶ A) (X : Over A) {P Q : Over X.left}
    (a : P ⟶ Q) (b : Q ⟶ (Over.pullback X.hom).obj (Over.mk c)) :
    Over.Hom.left (a ≫ b ≫ (Over.homMk (V := (Over.pullback X.hom).obj X)
      (pullback.lift ((pullbackSymmetry c X.hom).hom ≫
        Over.Hom.left (𝟙 ((Over.pullback c).obj X)) ≫ pullback.fst X.hom c) (pullback.snd c X.hom)
          (by erw [Over.id_left, Category.id_comp, pullbackSymmetry_hom_comp_fst]))
      (pullback.lift_snd _ _ _))) ≫ pullback.fst X.hom X.hom =
    Over.Hom.left (a ≫ b ≫ (Over.homMk (V := (Over.pullback X.hom).obj X)
      (pullback.lift ((pullbackSymmetry c X.hom).hom ≫
        Over.Hom.left (𝟙 ((Over.pullback c).obj X)) ≫ pullback.fst X.hom c) (pullback.snd c X.hom)
          (by erw [Over.id_left, Category.id_comp, pullbackSymmetry_hom_comp_fst]))
      (pullback.lift_snd _ _ _))) ≫ pullback.snd X.hom X.hom := by
  simp only [Over.comp_left, Category.assoc, Over.homMk_left, pullback.lift_fst, pullback.lift_snd,
    Over.id_left]
  erw [Category.id_comp, pullbackSymmetry_hom_comp_fst]

/-- The total map of a simplex of `Hom_A(X, X)` in the image of the transpose of the
identity `c^* X → c^* X` is the identity. -/
theorem totalMap_transpose_id {A K : SSet.{u}} (c : K ⟶ A) (X : Over A) {m : SimplexCategory}
    (x : ((pushforward X.hom).obj ((Over.pullback X.hom).obj X)).left.obj (op m))
    (hx : ∃ k, x = (overInternalHom.transpose c (𝟙 ((Over.pullback c).obj X))).left.app (op m) k) :
    (overInternalHom.totalMap (X := X) (Y := X) (K := stdSimplex.obj m) x).left = 𝟙 _ := by
  obtain ⟨k, rfl⟩ := hx
  apply pullback.hom_ext
  · simp only [overInternalHom.totalMap, Over.homMk_left, pullback.lift_fst, Category.id_comp]
  · simp only [overInternalHom.totalMap, Over.homMk_left, pullback.lift_snd, Category.id_comp]
    refine Eq.trans ?_ (Over.w
      ((overInternalHom.transpose c (𝟙 ((Over.pullback c).obj X))).left.app (op m) k).2)
    show Over.Hom.left (_ ≫ _) ≫ _ = Over.Hom.left (_ ≫ _) ≫ _
    exact transpose_id_diag c X _ _

/-- The transpose `K → Hom_A(X, X)` of the identity `c^* X → c^* X` over `K` (for `c : K → A`, for
instance a vertex `a : Δ⁰ → A`) lands in `Eq_A(X, X)`: its total maps are identities. -/
theorem transpose_id_mem_fiberwiseEquivalenceSubcomplex {A K : SSet.{u}} (c : K ⟶ A)
    (X : Over A) {n : SimplexCategoryᵒᵖ} (k : K.obj n) :
    (overInternalHom.transpose c (𝟙 ((Over.pullback c).obj X))).left.app n k ∈
      (fiberwiseEquivalenceSubcomplex X X).obj n := fun m θ ↦ by
  rw [totalMap_transpose_id c X _
    ⟨_, (NatTrans.naturality_apply (overInternalHom.transpose c (𝟙 _)).left θ.op k).symm⟩]
  exact wce_id _

/-- Exclusion: no simplex of `Hom_{Δ⁰}(∅, Δ⁰)` lies in `Eq_{Δ⁰}(∅, Δ⁰)` (its total map at a vertex
goes from an empty pull-back to one with a vertex), although `Hom_{Δ⁰}(∅, Δ⁰)` has a vertex. -/
theorem not_mem_fiberwiseEquivalenceSubcomplex (n : SimplexCategoryᵒᵖ)
    (x : ((pushforward (emptyOver.{u} Δ[0]).hom).obj
      ((Over.pullback (emptyOver.{u} Δ[0]).hom).obj (Over.mk (𝟙 Δ[0])))).left.obj n) :
    x ∉ (fiberwiseEquivalenceSubcomplex (emptyOver.{u} Δ[0]) (Over.mk (𝟙 Δ[0]))).obj n :=
  fun hx ↦ by
    refine not_wce_of _ ?_ ?_ (hx ⦋0⦌ (SimplexCategory.const ⦋0⦌ n.unop 0))
    · exact pullback.snd _ _
    · exact yonedaEquiv (pullback.lift (𝟙 _) _ (Category.comp_id _).symm)

/-- Degenerate case: every simplex of `Map_{Δ⁰}(∅, ∅)` lies in `Equiv_{Δ⁰}(∅, ∅)`. -/
theorem fibrewiseEquivalenceComponents_empty :
    fiberwiseEquivalenceComponents (emptyOver.{u} Δ[0]) (emptyOver Δ[0]) = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ ↦ ⟨Over.homMk (emptySSet.desc _) (hom_ext_of_toEmpty (𝟙 _) _ _),
    hom_ext_of_toEmpty (𝟙 _) _ _, fun _ ↦ isWeakEquivalence_of_toEmpty _ (pullback.fst _ _)⟩

/-- The vertex of `Map_A(X, X)` given by the identity of `X`, i.e. the pair of the curried
projection `Δ⁰ → Hom(X, X)` and the vertex of `Δ⁰`. -/
noncomputable def idVertex {A : SSet.{u}} (X : Over A) : (relativeMappingSpaceOver X X) _⦋0⦌ :=
  yonedaEquiv (toUnit Δ[0] ≫ pullback.lift (curry (fst X.left (𝟙_ _))) (𝟙 _)
    (by rw [← curry_natural_right, Category.id_comp]))

/-- The vertex of `Map_A(X, X)` given by `𝟙 X` lies in `Equiv_A(X, X)`: it decodes to `𝟙 X`, whose
fibre maps are identities. -/
theorem idVertex_mem_fiberwiseEquivalenceComponents {A : SSet.{u}} (X : Over A) :
    idVertex X ∈ (fiberwiseEquivalenceComponents X X).obj _ := fun w ↦ by
  refine ⟨𝟙 X, ?_, fun a ↦ ?_⟩
  · rw [idVertex, yonedaEquiv_naturality]
    erw [← yonedaEquiv_comp, Equiv.symm_apply_apply, Category.assoc, Category.assoc,
      pullback.lift_fst, uncurry_natural_left, uncurry_natural_left, uncurry_curry,
      whiskerLeft_fst, lift_fst, Over.id_left]
  · simp only [overFiberMap, Over.id_left, pullback.map_id]
    exact isWeakEquivalence_id _

open modelCategoryQuillen in
/-- `∅` is a Kan complex (every horn `Λ[n + 1, i]` has a vertex). -/
theorem empty_kan : KanComplex emptySSet.{u} := by
  change HomotopicalAlgebra.Fibration (terminal.from _)
  rw [modelCategoryQuillen.fibration_iff]
  intro A B s hs
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hs
  obtain ⟨n, ⟨i⟩⟩ := hs
  obtain ⟨j, hj⟩ := exists_ne i
  have hx : (stdSimplex.obj₀Equiv.symm i : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈ (horn.{u} _ i).obj _ :=
    (mem_horn_iff_notMem_range _ i).2 ⟨j, hj, fun ⟨z, hz⟩ ↦ hj (by
      have : i = j := hz
      exact this.symm)⟩
  exact ⟨fun {t _} _ ↦ (emptySSet_elim (t.app _ ⟨_, hx⟩)).elim⟩

/-- A map from a simplicial set mapping to `∅` to one with a vertex is not a weak
equivalence (test object the Kan complex `∅`). -/
theorem not_weq_of {P Q : SSet.{u}} (f : P ⟶ Q) (e : P ⟶ emptySSet.{u}) (q : Q _⦋0⦌) :
    ¬ IsWeakEquivalence f := fun h ↦ by
  have := empty_kan.{u}
  obtain ⟨b, -⟩ := (h emptySSet).1 e
  exact emptySSet_elim (b.app _ q)

/-- Exclusion: `Equiv_{Δ⁰}(∅, Δ⁰)` has no simplices (the fibre map `∅ → Δ⁰` of any vertex is not
a weak equivalence). -/
theorem not_mem_fiberwiseEquivalenceComponents (n : SimplexCategoryᵒᵖ)
    (x : (relativeMappingSpaceOver (emptyOver.{u} Δ[0]) (Over.mk (𝟙 Δ[0]))).obj n) :
    x ∉ (fiberwiseEquivalenceComponents (emptyOver.{u} Δ[0]) (Over.mk (𝟙 Δ[0]))).obj n :=
  fun hx ↦ by
    obtain ⟨φ, -, hφ⟩ := hx (SimplexCategory.const ⦋0⦌ n.unop 0)
    exact not_weq_of _ (pullback.fst _ _) (yonedaEquiv (pullback.lift
      (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) (Category.comp_id _)))
      (hφ (stdSimplex.obj₀Equiv.symm 0))

/-- `S•⁽⁰⁾ → S × S` is classified by the first projection: it is the pull-back of `p^univ`. -/
theorem universalSourceFibration_isPullback :
    IsPullback (pullback.fst _ _) universalSourceFibration.{v}.hom universalLeftFibration
      (fst classifierS.{v} classifierS.{v}) :=
  IsPullback.of_hasPullback _ _

/-- `S•⁽¹⁾ → S × S` is classified by the second projection: it is the pull-back of `p^univ`. -/
theorem universalTargetFibration_isPullback :
    IsPullback (pullback.fst _ _) universalTargetFibration.{v}.hom universalLeftFibration
      (snd classifierS.{v} classifierS.{v}) :=
  IsPullback.of_hasPullback _ _

/-- `universalIdentitySection : S → Hom_{S×S}(S•⁽⁰⁾, S•⁽¹⁾)` corresponds to the identity of `S•`:
it is the transpose of a map `diag^* S•⁽⁰⁾ → diag^* S•⁽¹⁾` over `S` that is the identity on the
`S•` coordinate (which, with the coordinate in `S`, determines it). -/
theorem universalIdentitySection_eq_transpose :
    ∃ φ : (Over.pullback (lift (𝟙 classifierS.{v}) (𝟙 _))).obj universalSourceFibration.{v} ⟶
        (Over.pullback (lift (𝟙 classifierS.{v}) (𝟙 _))).obj universalTargetFibration.{v},
      universalIdentitySection.{v} = overInternalHom.transpose (lift (𝟙 _) (𝟙 _)) φ ∧
      φ.left ≫ pullback.fst universalTargetFibration.{v}.hom (lift (𝟙 classifierS.{v}) (𝟙 _)) ≫
          pullback.fst universalLeftFibration (snd classifierS.{v} classifierS.{v}) =
        pullback.fst universalSourceFibration.{v}.hom (lift (𝟙 classifierS.{v}) (𝟙 _)) ≫
          pullback.fst universalLeftFibration (fst classifierS.{v} classifierS.{v}) :=
  ⟨_, rfl, by simp only [Over.homMk_left]; erw [pullback.lift_fst_assoc, pullback.lift_fst]; rfl⟩

/-- `K ◁ f` is the pull-back of `f` along `snd`. -/
theorem isPullback_whiskerLeft {K X A : SSet.{u}} (f : X ⟶ A) :
    IsPullback (snd K X) (K ◁ f) f (snd K A) :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp only [whiskerLeft_snd])
    (fun s ↦ lift (s.snd ≫ fst _ _) s.fst)
    (fun s ↦ by simp only [lift_snd])
    (fun s ↦ by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, s.condition])
    (fun s m h₁ h₂ ↦ by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [← h₂, Category.assoc, whiskerLeft_fst, lift_fst]
      · simp only [← h₁, lift_snd]))

/-- `K × -` preserves left fibrations. -/
theorem isLeftFibration_whiskerLeft (K : SSet.{u}) {X A : SSet.{u}} {f : X ⟶ A}
    (hf : IsLeftFibration f) : IsLeftFibration (K ◁ f) := fun n i hi ↦ by
  have := hf n i hi
  exact (isPullback_whiskerLeft (K := K) f).hasLiftingProperty _

/-- The fibre of `Δ¹ × X → Δ¹ × A` over `{e} × A` is `{e} × X`. -/
theorem isPullback_vertex {X A : SSet.{u}} (f : X ⟶ A) (e : Δ[0] ⟶ Δ[1]) :
    IsPullback (lift (stdSimplex.isTerminalObj₀.from X ≫ e) (𝟙 X)) f (Δ[1] ◁ f)
      (lift (stdSimplex.isTerminalObj₀.from A ≫ e) (𝟙 A)) := by
  have hX (g : X ⟶ Δ[0]) : g = stdSimplex.isTerminalObj₀.from X :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have w : lift (stdSimplex.isTerminalObj₀.from X ≫ e) (𝟙 X) ≫ Δ[1] ◁ f =
      f ≫ lift (stdSimplex.isTerminalObj₀.from A ≫ e) (𝟙 A) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, lift_fst, Category.assoc, lift_fst,
        ← Category.assoc, ← hX]
    · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd, Category.id_comp,
        Category.assoc, lift_snd, Category.comp_id]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s ↦ s.fst ≫ snd _ _) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ _ ↦ ?_)⟩⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have h : (s.fst ≫ Δ[1] ◁ f) ≫ fst _ _ =
          (s.snd ≫ lift (stdSimplex.isTerminalObj₀.from A ≫ e) (𝟙 A)) ≫ fst _ _ := by
        rw [s.condition]
      rw [Category.assoc, whiskerLeft_fst, Category.assoc, lift_fst] at h
      rw [Category.assoc, lift_fst, h, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ e) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [Category.assoc, lift_snd, Category.comp_id]
  · have h : (s.fst ≫ Δ[1] ◁ f) ≫ snd _ _ =
        (s.snd ≫ lift (stdSimplex.isTerminalObj₀.from A ≫ e) (𝟙 A)) ≫ snd _ _ := by
      rw [s.condition]
    rw [Category.assoc, whiskerLeft_snd, Category.assoc, lift_snd, Category.comp_id] at h
    rw [Category.assoc, h]
  · rw [← h₁, Category.assoc, lift_snd, Category.comp_id]

/-- The data of 5.3.14 for the identity morphism `F → F` of the classifying map of a left
fibration `X → A`: `W = Δ¹ × X`, the fibre identifications of `isPullback_vertex`, filler `𝟙`. -/
noncomputable def identityData {A : SSet.{u}} (X : Over A) (hX : IsLeftFibration X.hom) :
    ClassifiedMorphismData X X where
  W := Over.mk (Δ[1] ◁ X.hom)
  isLeftFibration := isLeftFibration_whiskerLeft _ hX
  e₀ := Over.isoMk (isPullback_vertex X.hom (stdSimplex.δ 1)).isoPullback
    (IsPullback.isoPullback_hom_snd _)
  e₁ := Over.isoMk (isPullback_vertex X.hom (stdSimplex.δ 0)).isoPullback
    (IsPullback.isoPullback_hom_snd _)
  filler := 𝟙 _
  filler_hom := Category.id_comp _
  filler_zero := by
    rw [Category.comp_id]
    exact (IsPullback.isoPullback_hom_fst _).symm

/-- For the identity data of a left fibration `X → A` (`W = Δ¹ × X`, filler `𝟙`), the induced
morphism `φ₁` of 5.3.14.2 is the identity of `X`. -/
theorem identityData_fiberMap {A : SSet.{u}} (X : Over A) (hX : IsLeftFibration X.hom) :
    (identityData X hX).fiberMap = 𝟙 X := by
  ext : 1
  change pullback.lift _ _ _ ≫ (isPullback_vertex X.hom (stdSimplex.δ 0)).isoPullback.inv = _
  rw [Iso.comp_inv_eq, Over.id_left, Category.id_comp]
  refine pullback.hom_ext ?_ ?_
  · erw [IsPullback.isoPullback_hom_fst]
  · erw [IsPullback.isoPullback_hom_snd]

/-- For the identity data of a left fibration `X → A`, the identification `X ≅ W₀` followed by
`W₀ → W = Δ¹ × X` is the inclusion `{0} × X`, as the filler `𝟙` forces (the 0-end law of 5.3.14). -/
theorem identityData_e₀_fst {A : SSet.{u}} (X : Over A) (hX : IsLeftFibration X.hom) :
    (identityData X hX).e₀.hom.left ≫ pullback.fst (Δ[1] ◁ X.hom)
        (lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ 1) (𝟙 A)) =
      lift (stdSimplex.isTerminalObj₀.from X.left ≫ stdSimplex.δ 1) (𝟙 X.left) :=
  (identityData X hX).filler_zero.symm.trans (Category.comp_id _)

/-- The inclusion `{1} ⊂ Δ¹` is a left fibration: the vertex `0` lies in every left horn,
and a map `Δⁿ⁺¹ → Δ¹` sending it to `1` is constant at `1`. -/
theorem isLeftFibration_δ_zero : IsLeftFibration (stdSimplex.{u}.δ (0 : Fin 2)) := by
  intro n i hi
  refine ⟨fun {t b} sq ↦ ⟨⟨⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩⟩⟩⟩
  have hx : (stdSimplex.obj₀Equiv.symm 0 : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈
      (horn.{u} (n + 1) i).obj _ :=
    (mem_horn_iff_notMem_range _ i).2 ⟨Fin.last _, (ne_of_lt hi).symm, fun ⟨z, hz⟩ ↦ by
      have : (0 : Fin (n + 2)) = Fin.last _ := hz
      exact absurd this Fin.last_pos.ne⟩
  have h0 := congrArg (fun φ ↦ φ.app _ ⟨_, hx⟩) sq.w
  have hb (j : Fin (n + 2)) : stdSimplex.obj₀Equiv (b.app _ (stdSimplex.obj₀Equiv.symm j)) =
      yonedaEquiv b j := by
    have h := yonedaEquiv_symm_app_objEquiv_symm (yonedaEquiv b)
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j)
    rw [Equiv.symm_apply_apply] at h
    exact (congrArg stdSimplex.obj₀Equiv h).trans rfl
  have h1 : yonedaEquiv b 0 = 1 := by
    rw [← hb]
    change _ = b.app _ (stdSimplex.obj₀Equiv.symm 0) at h0
    rw [← h0, stdSimplex.δ_zero_eq_const, comp_const]
    rfl
  apply SSet.yonedaEquiv.injective
  ext j
  rw [stdSimplex.δ_zero_eq_const, comp_const]
  have hr : SSet.yonedaEquiv b j = 1 :=
    le_antisymm (Fin.le_last _) (h1 ▸ stdSimplex.monotone_apply _ (Fin.zero_le j))
  rw [hr]
  rfl

/-- `{1} × Δ⁰ ⊂ Δ¹ × Δ⁰` is a left fibration (`{1} ⊂ Δ¹` followed by an isomorphism). -/
theorem isLeftFibration_lift_δ_zero :
    IsLeftFibration (lift (stdSimplex.{u}.δ (0 : Fin 2)) (𝟙 Δ[0])) := fun n i hi ↦ by
  have := isLeftFibration_δ_zero.{u} n i hi
  have : IsIso (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1])) :=
    ⟨⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
  have e : lift (stdSimplex.{u}.δ (0 : Fin 2)) (𝟙 Δ[0]) =
      stdSimplex.δ 0 ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from Δ[1]) :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [lift_fst, Category.assoc, lift_fst, Category.comp_id])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [e]
  infer_instance

/-- The left fibration `W = {1} ⊂ Δ¹` over `Δ¹ × Δ⁰`; it classifies the arrow `∅ → Δ⁰`
of `S`. -/
noncomputable def initialArrowTotal : Over ((Δ[1] : SSet.{u}) ⊗ Δ[0]) :=
  Over.mk (lift (stdSimplex.δ 0) (𝟙 Δ[0]))

/-- `W₀`, the fibre of `initialArrowTotal` over `{0} × Δ⁰` (it is empty). -/
noncomputable def initialArrowSource : Over (Δ[0] : SSet.{u}) :=
  (Over.pullback (lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫ stdSimplex.δ 1)
    (𝟙 (Δ[0] : SSet.{u})))).obj initialArrowTotal.{u}

/-- `W₁`, the fibre of `initialArrowTotal` over `{1} × Δ⁰` (it is a point). -/
noncomputable def initialArrowTarget : Over (Δ[0] : SSet.{u}) :=
  (Over.pullback (lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫ stdSimplex.δ 0)
    (𝟙 (Δ[0] : SSet.{u})))).obj initialArrowTotal.{u}

/-- The fibre `W₀` has no simplices. -/
theorem initialArrowSource_noSimplex (n : SimplexCategoryᵒᵖ)
    (z : initialArrowSource.{u}.left.obj n) : False := by
  have h := pullback.condition (f := initialArrowTotal.{u}.hom)
    (g := lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫ stdSimplex.δ 1) (𝟙 Δ[0]))
  have h' := congrArg (fun g ↦ (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ n.unop 0) ≫
    yonedaEquiv.symm z) ≫ g ≫ fst _ _) h
  simp only [initialArrowTotal, Over.mk_hom, stdSimplex.δ_zero_eq_const,
    stdSimplex.δ_one_eq_const] at h'
  repeat (erw [Category.assoc] at h')
  repeat (erw [lift_fst] at h')
  repeat (erw [comp_const] at h')
  have := congrArg yonedaEquiv h'
  erw [yonedaEquiv_const, yonedaEquiv_const] at this
  exact absurd (stdSimplex.obj₀Equiv.symm.injective this) (by decide)

/-- The data of 5.3.14 for the arrow `∅ → Δ⁰` of `S` (`A = Δ⁰`): `W = {1} ⊂ Δ¹`, `X = W₀ = ∅`,
`Y = W₁ = Δ⁰`, both identifications the identity, the filler the unique map `Δ¹ × ∅ → {1}`.
Source of the definition: Cisinski, Higher Categories and Homotopical Algebra, 5.3.14 (the
definition; the source prints no example). Model (not from the source): `F = ∅`, `G = Δ⁰`, the
morphism `F → G` of `Hom(Δ⁰, S)` classified by the left fibration `{1} ⊂ Δ¹`. Degenerate: `X` is
empty, so the laws `filler_hom` and `filler_zero` hold vacuously. -/
noncomputable def initialArrowData :
    ClassifiedMorphismData initialArrowSource.{u} initialArrowTarget.{u} where
  W := initialArrowTotal
  isLeftFibration := isLeftFibration_lift_δ_zero
  e₀ := Iso.refl _
  e₁ := Iso.refl _
  filler := stdSimplex.isTerminalObj₀.from _
  filler_hom := hom_ext_of_noSimplex (fun n z ↦ initialArrowSource_noSimplex n
    ((snd (Δ[1] : SSet.{u}) initialArrowSource.left).app n z)) _ _
  filler_zero := stdSimplex.isTerminalObj₀.hom_ext _ _

/-- For the arrow `∅ → Δ⁰` of `S`, the induced morphism `φ₁ : W₀ → W₁` is not an isomorphism: its
target fibre has a vertex and its source fibre has none. -/
theorem initialArrowData_fiberMap_not_isIso : ¬ IsIso initialArrowData.{u}.fiberMap := fun _ ↦
  initialArrowSource_noSimplex _ ((inv initialArrowData.{u}.fiberMap).left.app _
    (yonedaEquiv (pullback.lift (f := initialArrowTotal.{u}.hom)
      (g := lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫ stdSimplex.δ 0) (𝟙 Δ[0]))
      (𝟙 Δ[0]) (𝟙 Δ[0]) (by
        erw [Category.id_comp, Category.id_comp]
        show lift (stdSimplex.δ 0) (𝟙 Δ[0]) = _
        exact CartesianMonoidalCategory.hom_ext _ _ (by
          rw [lift_fst, lift_fst, stdSimplex.isTerminalObj₀.hom_ext
            (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _)]
          erw [Category.id_comp]) (stdSimplex.isTerminalObj₀.hom_ext _ _)))))

/-- The discrete simplicial set on `S`: every simplex set is `S`, every operator the
identity. -/
abbrev discreteSSet (S : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj S

/-- The value of a map `Δ[m] ⟶ S` into a discrete simplicial set. -/
def stdSimplexVal {S : Type u} {m : ℕ} (ψ : Δ[m] ⟶ discreteSSet S) : S := SSet.yonedaEquiv ψ

/-- The constant map `Δ[m] ⟶ S` at `c`. -/
def stdSimplexConst (S : Type u) (m : ℕ) (c : S) : Δ[m] ⟶ discreteSSet S :=
  SSet.yonedaEquiv.symm c

/-- A map `Δ[m] ⟶ S` into a discrete simplicial set is constant. -/
theorem app_stdSimplex_discrete {S : Type u} {m : ℕ} (ψ : Δ[m] ⟶ discreteSSet S)
    {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k) :
    ψ.app k y = stdSimplexVal ψ := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply ψ]
  rfl

/-- The discrete simplicial set is a Kan complex (a theorem, not an instance; it is put in
context where used). -/
theorem kanComplex_discreteSSet (S : Type u) : (discreteSSet S).KanComplex := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := ⟨i.succAbove 0, Fin.succAbove_ne _ _⟩
  refine ⟨stdSimplexConst S (n + 1) (stdSimplexVal (f j₀ hj₀)), fun j hj => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, app_stdSimplex_discrete, stdSimplexVal, stdSimplexConst,
    SSet.yonedaEquiv.apply_symm_apply]
  change stdSimplexVal (f j₀ hj₀) = stdSimplexVal (f j hj)
  cases n with
  | zero =>
    have : j = j₀ := by omega
    subst this; rfl
  | succ n =>
    rcases lt_trichotomy j₀ j with h | h | h
    · have := congrArg SSet.yonedaEquiv (hf j₀ j hj₀ hj h)
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, app_stdSimplex_discrete,
        app_stdSimplex_discrete] at this
      exact this
    · subst h; rfl
    · have := congrArg SSet.yonedaEquiv (hf j j₀ hj hj₀ h)
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, app_stdSimplex_discrete,
        app_stdSimplex_discrete] at this
      exact this.symm

/-- The swap `b ↦ ¬ b` of the discrete simplicial set on `Bool`. -/
def boolSwap : discreteSSet Bool ⟶ discreteSSet Bool where
  app _ := TypeCat.ofHom not
  naturality _ _ _ := rfl

/-- The swap is an involution. -/
theorem boolSwap_boolSwap : boolSwap ≫ boolSwap = 𝟙 (discreteSSet Bool) := by
  ext n b
  exact Bool.not_not b

/-- The projection `Δ¹ × D → Δ¹` (`D` the discrete simplicial set on `Bool`) is a left
fibration: the pull-back along `Δ¹ → Δ⁰` of the Kan fibration `D → Δ⁰`. -/
theorem isLeftFibration_fst_discrete :
    IsLeftFibration (fst (Δ[1] : SSet.{0}) (discreteSSet Bool)) := fun n i _ ↦ by
  have := kanComplex_discreteSSet Bool
  have : HasLiftingProperty Λ[n + 1, i].ι (terminalIsTerminal.from (discreteSSet Bool)) :=
    (inferInstance : HasLiftingProperty Λ[n + 1, i].ι (terminal.from (discreteSSet Bool)))
  exact (IsPullback.of_is_product' (tensorProductIsBinaryProduct (Δ[1] : SSet.{0})
    (discreteSSet Bool)) terminalIsTerminal).flip.hasLiftingProperty Λ[n + 1, i].ι

/-- The swap as an automorphism of the discrete simplicial set on `Bool`. -/
def boolSwapIso : discreteSSet Bool ≅ discreteSSet Bool :=
  ⟨boolSwap, boolSwap, boolSwap_boolSwap, boolSwap_boolSwap⟩

/-- `Δ¹ × D` over `Δ¹`, `D` the discrete simplicial set on `Bool`. -/
noncomputable def boolCylinder : Over (Δ[1] : SSet.{0}) :=
  Over.mk (fst (Δ[1] : SSet.{0}) (discreteSSet Bool))

/-- The swap automorphism `Δ¹ × D ≅ Δ¹ × D` over `Δ¹`, `Δ¹ ◁ boolSwap`. -/
noncomputable def boolCylinderSwap : boolCylinder ≅ boolCylinder :=
  Over.isoMk (whiskerLeftIso Δ[1] boolSwapIso) (whiskerLeft_fst _ _)

/-- The data of 5.3.14 over `A = Δ¹` for the automorphism of the left fibration `Δ¹ × D → Δ¹`
(`D` the discrete simplicial set on `Bool`) that swaps the two sheets: `W = Δ¹ × (Δ¹ × D)`, the
filler `𝟙`, and `Y ≅ W₁` the identification of `identityData` precomposed with the swap.
Source of the definition: Cisinski, Higher Categories and Homotopical Algebra, 5.3.14 (the
definition; the source prints no example). Example (not from the source): `F = G` the constant
functor at the two-point space `D`, the morphism `F → G` of `Hom(Δ¹, S)` the swap of `D`.
This is a degenerate example: `W = Δ¹ × X` and the filler is `𝟙`; the swap sits only in `e₁`. -/
noncomputable def boolSwapData : ClassifiedMorphismData boolCylinder boolCylinder :=
  { identityData boolCylinder isLeftFibration_fst_discrete with
    e₁ := boolCylinderSwap ≪≫ (identityData boolCylinder isLeftFibration_fst_discrete).e₁ }

/-- For the swap data, the induced morphism `φ₁` of 5.3.14.2 is the swap of the two sheets. -/
theorem boolSwapData_fiberMap : boolSwapData.fiberMap = boolCylinderSwap.hom := by
  have e : boolSwapData.fiberMap =
      (identityData boolCylinder isLeftFibration_fst_discrete).fiberMap ≫
        boolCylinderSwap.inv := by
    rw [ClassifiedMorphismData.fiberMap, ClassifiedMorphismData.fiberMap, Category.assoc]
    rfl
  exact e.trans ((congrArg (· ≫ boolCylinderSwap.inv)
    (identityData_fiberMap boolCylinder isLeftFibration_fst_discrete)).trans (Category.id_comp _))

/-- For the swap data, `φ₁` is not the identity: it moves the vertex `(0, true)` of `Δ¹ × D`. -/
theorem boolSwapData_fiberMap_ne_id : boolSwapData.fiberMap ≠ 𝟙 boolCylinder := fun h ↦ by
  rw [boolSwapData_fiberMap] at h
  have h' := congrArg (fun φ : boolCylinder ⟶ boolCylinder ↦
    (φ.left ≫ snd _ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, true)) h
  exact Bool.false_ne_true h'

/-- `φ₁` followed by `Y ≅ W₁` is the restriction of the filler to `{1} × X` (5.3.14.2). -/
theorem classifiedMorphismData_fibreMap_comp {A : SSet.{u}} {X Y : Over A}
    (d : ClassifiedMorphismData X Y) : (d.fiberMap ≫ d.e₁.hom).left ≫ pullback.fst _ _ =
      lift (stdSimplex.isTerminalObj₀.from X.left ≫ stdSimplex.δ 0) (𝟙 X.left) ≫ d.filler := by
  rw [ClassifiedMorphismData.fiberMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact pullback.lift_fst _ _ _

/-- `E` is the transpose of the evaluation map `ev : Δ¹ × Hom(Δ¹, S) → S`. -/
theorem uncurry_universalMorphism :
    uncurry universalMorphism.{v} =
      lift (snd _ _) (fst _ _) ≫ (ihom.ev Δ[1]).app classifierS.{v} :=
  uncurry_curry _

/-- `V → Δ¹ × B`, classified by `f : B → Hom(Δ¹, S)`, is the pull-back of `p^univ` along
`Δ¹ × B → Δ¹ × Hom(Δ¹, S) → S` (5.3.17.2 pasted with 5.3.17.1). -/
theorem morphismFibration_isPullback {B : SSet.{v + 1}}
    (f : B ⟶ (ihom Δ[1]).obj classifierS.{v}) :
    IsPullback (pullback.fst _ _ ≫ pullback.fst _ _) (morphismFibration f).hom
      universalLeftFibration ((Δ[1] ◁ f) ≫ (ihom.ev Δ[1]).app classifierS.{v}) :=
  (IsPullback.of_hasPullback universalMorphismFibration.{v}.hom (Δ[1] ◁ f)).paste_horiz
    (IsPullback.of_hasPullback _ _)

/-- Base change along equal maps gives isomorphic objects. -/
theorem pullback_obj_iso_of_eq {B C : SSet.{u}} {f g : B ⟶ C} (h : f = g) (Z : Over C) :
    Nonempty ((Over.pullback f).obj Z ≅ (Over.pullback g).obj Z) := by
  subst h
  exact ⟨Iso.refl _⟩

/-- `V` for the identity of `Hom(Δ¹, S)` is `π`. -/
theorem morphismFibration_id :
    Nonempty (morphismFibration (𝟙 ((ihom Δ[1]).obj classifierS.{v})) ≅
      universalMorphismFibration.{v}) := by
  obtain ⟨e⟩ := pullback_obj_iso_of_eq
    (MonoidalCategory.whiskerLeft_id Δ[1] ((ihom Δ[1]).obj classifierS.{v}))
    universalMorphismFibration.{v}
  exact ⟨e ≪≫ Over.pullbackId.app _⟩

/-- `×` sends a pair of simplices of `S` to the simplex whose chosen pull-backs are the fibre
products of the chosen pull-backs of the two factors. -/
theorem leftFibrationClassifier_prod_fam (n : SimplexCategoryᵒᵖ)
    (x : (classifierS.{v} ⊗ classifierS.{v}).obj n) {m : ℕ}
    (f : Fin (m + 1) →o Fin (n.unop.len + 1)) :
    ((leftFibrationClassifier.prod.app n x).1.fam f : SSet.{v}) =
      pullback (((fst classifierS.{v} classifierS.{v}).app n x).1.hom f)
        (((snd classifierS.{v} classifierS.{v}).app n x).1.hom f) :=
  rfl

/-- The chosen pull-back of `σ × τ` along `f` is a fibre product of those of `σ` and `τ`. -/
theorem simplex_prod_isPullback {n : SimplexCategory} (σ τ : ObjectClassifier.Simplex.{v} n)
    {m : ℕ} (f : Fin (m + 1) →o Fin (n.len + 1)) :
    ∃ (π₁ : (σ.prod τ).fam f ⟶ σ.fam f) (π₂ : (σ.prod τ).fam f ⟶ τ.fam f),
      π₁ ≫ σ.hom f = (σ.prod τ).hom f ∧ IsPullback π₁ π₂ (σ.hom f) (τ.hom f) :=
  ⟨pullback.fst _ _, pullback.snd _ _, rfl, IsPullback.of_hasPullback _ _⟩

/-- Degenerate case: an empty factor gives an empty product (`x × ∅ = ∅`, simplexwise). -/
theorem simplex_prod_fam_isEmpty {n : SimplexCategory} (σ τ : ObjectClassifier.Simplex.{v} n)
    {m : ℕ} (f : Fin (m + 1) →o Fin (n.len + 1)) (h : ∀ k, IsEmpty ((σ.fam f).obj k)) (k) :
    IsEmpty (((σ.prod τ).fam f).obj k) :=
  ⟨fun z ↦ (h k).false ((pullback.fst (σ.hom f) (τ.hom f)).app k z)⟩

/-- Degenerate case: the product of the empty family is the final object `e`: its chosen
pull-backs are the `Δᵐ` themselves. -/
theorem simplex_pi_hom_isIso_of_isEmpty {I : Type v} [IsEmpty I] {n : SimplexCategory}
    (σ : I → ObjectClassifier.Simplex.{v} n) {m : ℕ} (f : Fin (m + 1) →o Fin (n.len + 1)) :
    IsIso ((ObjectClassifier.Simplex.pi σ).hom f) := by
  change IsIso (WidePullback.base fun i ↦ (σ i).hom f)
  exact ⟨⟨WidePullback.lift (𝟙 _) (fun i ↦ isEmptyElim i) (fun i ↦ isEmptyElim i),
    WidePullback.hom_ext _ _ _ (fun i ↦ isEmptyElim i)
      (by rw [Category.assoc, WidePullback.lift_base, Category.comp_id, Category.id_comp]),
    WidePullback.lift_base _ _ _ _⟩⟩

/-- An empty factor gives an empty `I`-indexed product. -/
theorem simplex_pi_fam_isEmpty {I : Type v} {n : SimplexCategory}
    (σ : I → ObjectClassifier.Simplex.{v} n) (i : I) {m : ℕ} (f : Fin (m + 1) →o Fin (n.len + 1))
    (h : ∀ k, IsEmpty (((σ i).fam f).obj k)) (k) :
    IsEmpty (((ObjectClassifier.Simplex.pi σ).fam f).obj k) :=
  ⟨fun z ↦ (h k).false ((WidePullback.π (fun j ↦ (σ j).hom f) i).app k z)⟩

/-- The sub-simplicial set `Δ¹ × {true} ∪ {1} × D` of `Δ¹ × D`, `D` discrete on `Bool`: a simplex
`(σ, b)` lies in it if `b` is `true` or every vertex of `σ` is `1`. -/
def sheetSubcomplex : ((Δ[1] : SSet.{0}) ⊗ discreteSSet Bool).Subcomplex where
  obj n := {x | x.2 = true ∨ ∀ j, stdSimplex.asOrderHom x.1 j = 1}
  map θ x hx := by
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr fun j ↦ h (θ.unop.toOrderHom j)

/-- Membership in `Δ¹ × {true} ∪ {1} × D`, spelled out (it holds by definition). -/
theorem mem_sheetSubcomplex {n : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{0}) ⊗ discreteSSet Bool).obj n) :
    x ∈ sheetSubcomplex.obj n ↔ x.2 = true ∨ ∀ j, stdSimplex.asOrderHom x.1 j = 1 :=
  Iff.rfl

/-- The vertices of the image of a simplex `y` under a map `g : Δᵏ → Δ¹` are the values of
`g` at the vertices of `y`. -/
theorem stdSimplex_app_asOrderHom {k : ℕ} (g : (Δ[k] : SSet.{0}) ⟶ Δ[1])
    {m : SimplexCategoryᵒᵖ} (y : (Δ[k] : SSet.{0}).obj m) (j : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom (g.app m y) j =
      stdSimplex.asOrderHom (yonedaEquiv g) (stdSimplex.asOrderHom y j) := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply g, ← stdSimplex.objEquiv.symm_apply_apply y]
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  rfl

/-- The projection of `Δ¹ × {true} ∪ {1} × D` to `Δ¹` is a left fibration: a lift in `Δ¹ × D`
exists, its `D` coordinate is that of the vertex `0` of the horn, and if that is `false` then the
vertex `0` lies over `1`, so the whole simplex does. -/
theorem isLeftFibration_sheet :
    IsLeftFibration (sheetSubcomplex.ι ≫ fst (Δ[1] : SSet.{0}) (discreteSSet Bool)) :=
  fun n i hi ↦ by
  have hD := isLeftFibration_fst_discrete n i hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  have sq' : CommSq (t ≫ sheetSubcomplex.ι) Λ[n + 1, i].ι
      (fst (Δ[1] : SSet.{0}) (discreteSSet Bool)) b := ⟨by rw [Category.assoc, sq.w]⟩
  have hx : (stdSimplex.obj₀Equiv.symm 0 : (Δ[n + 1] : SSet.{0}) _⦋0⦌) ∈
      (horn.{0} (n + 1) i).obj _ :=
    (mem_horn_iff_notMem_range _ i).2 ⟨Fin.last _, (ne_of_lt hi).symm, fun ⟨z, hz⟩ ↦ by
      have : (0 : Fin (n + 2)) = Fin.last _ := hz
      exact absurd this Fin.last_pos.ne⟩
  have hv := congrArg (fun φ ↦ φ.app _ ⟨_, hx⟩) sq'.fac_left
  have hmem := (t.app _ ⟨_, hx⟩).2
  have hrange : Subcomplex.range sq'.lift ≤ sheetSubcomplex := by
    rintro m _ ⟨y, rfl⟩
    have hc : (sq'.lift.app m y).2 = (sq'.lift.app _ (stdSimplex.obj₀Equiv.symm 0)).2 := by
      change (sq'.lift ≫ snd _ _).app m y = (sq'.lift ≫ snd _ _).app (op ⦋0⦌) _
      rw [app_stdSimplex_discrete, app_stdSimplex_discrete]
    have hb : ∀ (m' : SimplexCategoryᵒᵖ) (y' : (Δ[n + 1] : SSet.{0}).obj m'),
        (sq'.lift.app m' y').1 = b.app m' y' := fun m' y' ↦
      congrArg (fun φ ↦ φ.app m' y') sq'.fac_right
    change (sq'.lift.app _ (stdSimplex.obj₀Equiv.symm 0)) =
      sheetSubcomplex.ι.app _ (t.app _ ⟨_, hx⟩) at hv
    rcases hmem with h | h
    · refine Or.inl (hc.trans ?_)
      rw [hv]; exact h
    · refine Or.inr fun j ↦ ?_
      have h0 := h 0
      change stdSimplex.asOrderHom (sheetSubcomplex.ι.app _ (t.app _ ⟨_, hx⟩)).1 0 = 1 at h0
      rw [← hv, hb, stdSimplex_app_asOrderHom] at h0
      rw [hb, stdSimplex_app_asOrderHom]
      refine le_antisymm (Fin.le_last _) (h0 ▸ (stdSimplex.asOrderHom (yonedaEquiv b)).monotone
        (Fin.zero_le _))
  exact ⟨⟨{ l := Subcomplex.lift sq'.lift hrange
            fac_left := by rw [← cancel_mono sheetSubcomplex.ι, Category.assoc,
              Subcomplex.lift_ι, sq'.fac_left]
            fac_right := by rw [← Category.assoc, Subcomplex.lift_ι, sq'.fac_right] }⟩⟩

/-- Every vertex of a simplex in the image of `δ¹ : Δ⁰ → Δ¹` is `0`. -/
theorem asOrderHom_δ_one_app (m : SimplexCategoryᵒᵖ) (y : (Δ[0] : SSet.{0}).obj m)
    (j : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2)).app m y) j = 0 := by
  have h : stdSimplex.asOrderHom y j = 0 := Fin.fin_one_eq_zero _
  change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (stdSimplex.asOrderHom y j) = 0
  rw [h]; rfl

/-- Every vertex of a simplex in the image of `δ⁰ : Δ⁰ → Δ¹` is `1`. -/
theorem asOrderHom_δ_zero_app (m : SimplexCategoryᵒᵖ) (y : (Δ[0] : SSet.{0}).obj m)
    (j : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app m y) j = 1 := by
  have h : stdSimplex.asOrderHom y j = 0 := Fin.fin_one_eq_zero _
  change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (stdSimplex.asOrderHom y j) = 1
  rw [h]; rfl

/-- The constant map to `D` at `true`. -/
def constTrue (P : SSet.{0}) : P ⟶ discreteSSet Bool where
  app _ := TypeCat.ofHom fun _ ↦ true
  naturality _ _ _ := rfl

/-- The constant map to `D` at `false`. -/
def constFalse (P : SSet.{0}) : P ⟶ discreteSSet Bool where
  app _ := TypeCat.ofHom fun _ ↦ false
  naturality _ _ _ := rfl

/-- A map followed by the constant map at `true` is the constant map at `true`. -/
theorem comp_constTrue {P Q : SSet.{0}} (g : P ⟶ Q) : g ≫ constTrue Q = constTrue P := rfl

/-- The left fibration `π : W → Δ¹ × Δ⁰`, `W = Δ¹ × {true} ∪ {1} × D`. -/
noncomputable def sheetTotal : Over ((Δ[1] : SSet.{0}) ⊗ Δ[0]) :=
  Over.mk (lift (sheetSubcomplex.ι ≫ fst _ _) (stdSimplex.isTerminalObj₀.from _))

/-- `π : W → Δ¹ × Δ⁰` is a left fibration (the projection to `Δ¹` followed by `Δ¹ ≅ Δ¹ × Δ⁰`). -/
theorem isLeftFibration_sheetTotal : IsLeftFibration sheetTotal.hom := fun n i hi ↦ by
  have : IsIso (lift (𝟙 (Δ[1] : SSet.{0})) (stdSimplex.isTerminalObj₀.from Δ[1])) :=
    ⟨⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
  have e : sheetTotal.hom = (sheetSubcomplex.ι ≫ fst (Δ[1] : SSet.{0}) (discreteSSet Bool)) ≫
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from Δ[1]) :=
    CartesianMonoidalCategory.hom_ext _ _
      (by simp only [sheetTotal, Over.mk_hom, lift_fst, Category.assoc, Category.comp_id])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [e]
  have h2 : HasLiftingProperty Λ[n + 1, i].ι
      (lift (𝟙 (Δ[1] : SSet.{0})) (stdSimplex.isTerminalObj₀.from Δ[1])) :=
    HasLiftingProperty.of_right_iso _ _
  exact @HasLiftingProperty.of_comp_right _ _ _ _ _ _ _ _ _ _ h2 (isLeftFibration_sheet n i hi)

/-- `W₀`, the fibre of `W` over `{0} × Δ⁰`: the single vertex `(0, true)`. -/
noncomputable def sheetSource : Over (Δ[0] : SSet.{0}) :=
  (Over.pullback (lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) ≫ stdSimplex.δ 1)
    (𝟙 (Δ[0] : SSet.{0})))).obj sheetTotal

/-- `W₁`, the fibre of `W` over `{1} × Δ⁰`: the two vertices `(1, true)` and `(1, false)`. -/
noncomputable def sheetTarget : Over (Δ[0] : SSet.{0}) :=
  (Over.pullback (lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) ≫ stdSimplex.δ 0)
    (𝟙 (Δ[0] : SSet.{0})))).obj sheetTotal

/-- `p : W₀ → Δ⁰` is a left fibration (a pull-back of `π`), as 5.3.14 asks of `X`. -/
theorem isLeftFibration_sheetSource : IsLeftFibration sheetSource.hom := fun n i hi ↦ by
  have := isLeftFibration_sheetTotal n i hi
  exact (IsPullback.of_hasPullback sheetTotal.hom _).hasLiftingProperty _

/-- `q : W₁ → Δ⁰` is a left fibration (a pull-back of `π`), as 5.3.14 asks of `Y`. -/
theorem isLeftFibration_sheetTarget : IsLeftFibration sheetTarget.hom := fun n i hi ↦ by
  have := isLeftFibration_sheetTotal n i hi
  exact (IsPullback.of_hasPullback sheetTotal.hom _).hasLiftingProperty _

/-- The filler `φ : Δ¹ × W₀ → W`, `(s, x) ↦ (s, true)`: the sheet `Δ¹ × {true}`. -/
noncomputable def sheetFiller : (Δ[1] : SSet.{0}) ⊗ sheetSource.left ⟶ sheetTotal.left :=
  Subcomplex.lift (lift (fst _ _) (constTrue _)) (by rintro m _ ⟨y, rfl⟩; exact Or.inl rfl)

/-- The filler, followed by `W ⊂ Δ¹ × D`, is `(s, x) ↦ (s, true)`. -/
theorem sheetFiller_ι : sheetFiller ≫ sheetSubcomplex.ι =
    lift (fst (Δ[1] : SSet.{0}) sheetSource.left) (constTrue _) := rfl

/-- The `Δ¹` coordinate of the filler is the projection. -/
theorem sheetFiller_ι_fst : sheetFiller ≫ sheetSubcomplex.ι ≫ fst _ _ =
    fst (Δ[1] : SSet.{0}) sheetSource.left :=
  (Category.assoc _ _ _).symm.trans (by rw [sheetFiller_ι, lift_fst])

/-- The `D` coordinate of the filler is constantly `true`. -/
theorem sheetFiller_ι_snd : sheetFiller ≫ sheetSubcomplex.ι ≫ snd _ _ = constTrue _ :=
  (Category.assoc _ _ _).symm.trans (by rw [sheetFiller_ι, lift_snd])

/-- The filler lies over `Δ¹ × Δ⁰`. -/
theorem sheetFiller_hom : sheetFiller ≫ sheetTotal.hom = Δ[1] ◁ sheetSource.hom :=
  CartesianMonoidalCategory.hom_ext _ _
    (by
      change (sheetFiller ≫ sheetSubcomplex.ι) ≫ fst _ _ = _
      rw [sheetFiller_ι, lift_fst, whiskerLeft_fst])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The simplices of `W₀` lie over the vertex `0` of `Δ¹`. -/
theorem sheetSource_fst_ι_fst :
    pullback.fst sheetTotal.hom (lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) ≫
      stdSimplex.δ 1) (𝟙 (Δ[0] : SSet.{0}))) ≫ sheetSubcomplex.ι ≫ fst _ _ =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 1 := by
  have h := congrArg (· ≫ fst _ _) (pullback.condition (f := sheetTotal.hom)
    (g := lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) ≫ stdSimplex.δ 1) (𝟙 Δ[0])))
  simp only [sheetTotal, Over.mk_hom, Category.assoc, lift_fst] at h
  refine h.trans ?_
  simp only [← Category.assoc]
  exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The filler restricts on `{0} × W₀` to the inclusion `W₀ → W`: a simplex of `W₀` lies over `0`,
so its `D` coordinate is `true`. -/
theorem sheetFiller_zero :
    lift (stdSimplex.isTerminalObj₀.from sheetSource.left ≫ stdSimplex.δ 1) (𝟙 _) ≫
      sheetFiller = (Iso.refl sheetSource).hom.left ≫ pullback.fst _ _ := by
  refine (cancel_mono sheetSubcomplex.ι).1 ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · change lift (stdSimplex.isTerminalObj₀.from sheetSource.left ≫ stdSimplex.δ 1)
        (𝟙 sheetSource.left) ≫ (sheetFiller ≫ sheetSubcomplex.ι ≫ fst _ _) =
      pullback.fst sheetTotal.hom (lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) ≫
        stdSimplex.δ 1) (𝟙 (Δ[0] : SSet.{0}))) ≫ sheetSubcomplex.ι ≫ fst _ _
    exact (congrArg (_ ≫ ·) sheetFiller_ι_fst).trans ((lift_fst _ _).trans
      ((congrArg (· ≫ stdSimplex.δ 1) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
        sheetSource_fst_ι_fst.symm))
  · change lift (stdSimplex.isTerminalObj₀.from sheetSource.left ≫ stdSimplex.δ 1)
        (𝟙 sheetSource.left) ≫ (sheetFiller ≫ sheetSubcomplex.ι ≫ snd _ _) =
      pullback.fst sheetTotal.hom (lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) ≫
        stdSimplex.δ 1) (𝟙 (Δ[0] : SSet.{0}))) ≫ sheetSubcomplex.ι ≫ snd _ _
    refine (congrArg (_ ≫ ·) sheetFiller_ι_snd).trans ?_
    ext m z
    rcases ((pullback.fst _ _ : sheetSource.left ⟶ sheetTotal.left).app m z).2 with h | h
    · exact h.symm
    · exfalso
      have h0 := h 0
      have e := congrArg (fun φ ↦ stdSimplex.asOrderHom (φ.app m z) 0) sheetSource_fst_ι_fst
      simp only at e
      erw [asOrderHom_δ_one_app] at e
      erw [h0] at e
      exact absurd e (by decide)

/-- Data of 5.3.14 whose `φ₁` includes a point into a two-point space, for the left fibration
over `Δ¹` with fibres a point and two points (by 5.3.14 the classified morphism is essentially
the inclusion of a point into a two-point space; this identification is not formalised here)
(`A = Δ⁰`), the base case to which the source reduces 5.3.16 (printed page 213, pdf page 229):
`W = Δ¹ × {true} ∪ {1} × D ⊂ Δ¹ × D`, a left fibration over `Δ¹ × Δ⁰` (not a product);
`X = W₀` (the vertex `(0, true)`), `Y = W₁` (the vertices `(1, true)`, `(1, false)`),
both identifications the identity; the filler `Δ¹ × W₀ → W` is the sheet `Δ¹ × {true}`.
`A = Δ⁰`, universe 0: the components over `A` hold by terminality; `e₀`, `e₁` are `Iso.refl` since
`X`, `Y` are defined as `W₀`, `W₁`.
Source of the definition (it gives no example): Cisinski, Higher Categories and
Homotopical Algebra, 5.3.14, printed page 211, pdf page 227. -/
noncomputable def sheetInclData : ClassifiedMorphismData sheetSource sheetTarget where
  W := sheetTotal
  isLeftFibration := isLeftFibration_sheetTotal
  e₀ := Iso.refl _
  e₁ := Iso.refl _
  filler := sheetFiller
  filler_hom := sheetFiller_hom
  filler_zero := sheetFiller_zero

/-- The `D` coordinate `W₁ → D` of the fibre over `1`. -/
noncomputable def sheetTargetSheet : sheetTarget.left ⟶ discreteSSet Bool :=
  pullback.fst _ _ ≫ sheetSubcomplex.ι ≫ snd _ _

/-- Helper, true of every `ClassifiedMorphismData` (pull-backs of `π`;
`classifiedMorphismData_fibreMap_comp` at this term): the construction (5.3.14.2) read at the term;
not a theorem of the source. `X = W₀` and `Y = W₁` are left fibrations over `Δ⁰`, and the fibre at
`1` of the filler is the morphism `φ₁ : X → Y`: followed by `Y ≅ W₁ ⊂ W` it is the filler on
`{1} × X`. -/
theorem sheetInclData_fiberMap_restrict :
    IsLeftFibration sheetSource.hom ∧ IsLeftFibration sheetTarget.hom ∧
      (sheetInclData.fiberMap ≫ sheetInclData.e₁.hom).left ≫ pullback.fst _ _ =
        lift (stdSimplex.isTerminalObj₀.from sheetSource.left ≫ stdSimplex.δ 0) (𝟙 _) ≫
          sheetInclData.filler :=
  ⟨isLeftFibration_sheetSource, isLeftFibration_sheetTarget,
    classifiedMorphismData_fibreMap_comp sheetInclData⟩

/-- First theorem at the model (5.3.14.2 computed): `φ₁` sends `W₀` into the sheet `true` of `W₁`,
i.e. the vertex `(0, true)` goes to `(1, true)`. Here `φ₁` is the map on fibres over `1` induced
by the filler.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.3.14.
See more: Lurie, Kerodon. -/
theorem sheetInclData_fiberMap_sheet :
    sheetInclData.fiberMap.left ≫ sheetTargetSheet = constTrue _ := by
  have h := classifiedMorphismData_fibreMap_comp sheetInclData
  change (sheetInclData.fiberMap ≫ 𝟙 _).left ≫ pullback.fst _ _ =
    _ ≫ sheetFiller at h
  rw [Category.comp_id] at h
  change sheetInclData.fiberMap.left ≫ pullback.fst _ _ ≫ sheetSubcomplex.ι ≫ snd _ _ = _
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ sheetSubcomplex.ι ≫ snd _ _) h)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sheetFiller_ι_snd).trans
      (comp_constTrue _)))

/-- The vertex `(1, false)` of `W`. -/
noncomputable def sheetFalseVertex : (Δ[0] : SSet.{0}) ⟶ sheetTotal.left :=
  Subcomplex.lift (lift (stdSimplex.δ 0) (constFalse _))
    (by rintro m _ ⟨y, rfl⟩; exact Or.inr fun j ↦ asOrderHom_δ_zero_app m y j)

/-- The vertex `(1, false)` of `W` lies over `{1} × Δ⁰`. -/
theorem sheetFalseVertex_hom : sheetFalseVertex ≫ sheetTotal.hom = 𝟙 _ ≫
    lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) ≫ stdSimplex.δ 0) (𝟙 Δ[0]) :=
  CartesianMonoidalCategory.hom_ext _ _
    (by
      change (sheetFalseVertex ≫ sheetSubcomplex.ι) ≫ fst _ _ = _
      rw [Category.id_comp, lift_fst, stdSimplex.isTerminalObj₀.hom_ext
        (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _), Category.id_comp]
      exact lift_fst _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The vertex `(0, true)` of `W`. -/
noncomputable def sheetTrueVertex : (Δ[0] : SSet.{0}) ⟶ sheetTotal.left :=
  Subcomplex.lift (lift (stdSimplex.δ 1) (constTrue _)) (by rintro m _ ⟨y, rfl⟩; exact Or.inl rfl)

/-- The vertex `(0, true)` of `W` lies over `{0} × Δ⁰`. -/
theorem sheetTrueVertex_hom : sheetTrueVertex ≫ sheetTotal.hom = 𝟙 _ ≫
    lift (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) ≫ stdSimplex.δ 1) (𝟙 Δ[0]) :=
  CartesianMonoidalCategory.hom_ext _ _
    (by
      change (sheetTrueVertex ≫ sheetSubcomplex.ι) ≫ fst _ _ = _
      rw [Category.id_comp, lift_fst, stdSimplex.isTerminalObj₀.hom_ext
        (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _), Category.id_comp]
      exact lift_fst _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- `X = W₀` is not empty: it has the vertex `(0, true)`. -/
theorem sheetSource_nonempty : Nonempty (sheetSource.left _⦋0⦌) :=
  ⟨yonedaEquiv (pullback.lift sheetTrueVertex (𝟙 _) sheetTrueVertex_hom)⟩

/-- `φ₁ : W₀ → W₁` is not an isomorphism: it misses the vertex `(1, false)`. -/
theorem sheetInclData_fiberMap_not_isIso : ¬ IsIso sheetInclData.fiberMap := by
  intro hI
  have hq : sheetTargetSheet = constTrue _ := by
    rw [← Category.id_comp sheetTargetSheet, ← Over.id_left, ← IsIso.inv_hom_id
      sheetInclData.fiberMap, Over.comp_left, Category.assoc,
      sheetInclData_fiberMap_sheet, comp_constTrue]
  have e := congrArg (fun φ ↦ (pullback.lift _ _ sheetFalseVertex_hom ≫ φ).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)) hq
  have hl : pullback.lift sheetFalseVertex (𝟙 Δ[0]) sheetFalseVertex_hom ≫ sheetTargetSheet =
      constFalse _ := by
    rw [sheetTargetSheet]
    erw [pullback.lift_fst_assoc]
    exact (Category.assoc _ _ _).symm.trans (lift_snd _ _)
  simp only at e
  rw [hl] at e
  exact Bool.false_ne_true e

/-- Separation from the terms on record: here `X` has a vertex and `φ₁` is not invertible; for
`initialArrowData` the source `X` is empty, and for `boolSwapData` and `identityData` at
`sheetSource` `φ₁` is invertible. -/
theorem sheetInclData_separation :
    Nonempty (sheetSource.left _⦋0⦌) ∧ ¬ IsIso sheetInclData.fiberMap ∧
      IsEmpty (initialArrowSource.{0}.left _⦋0⦌) ∧ IsIso boolSwapData.fiberMap ∧
      IsIso (identityData sheetSource isLeftFibration_sheetSource).fiberMap := by
  refine ⟨sheetSource_nonempty, sheetInclData_fiberMap_not_isIso,
    ⟨initialArrowSource_noSimplex _⟩, ?_, ?_⟩
  · rw [boolSwapData_fiberMap]; infer_instance
  · rw [identityData_fiberMap]; infer_instance

/-- Two simplices of `Δ¹` with the same vertices are equal. -/
theorem stdSimplex_one_obj_ext {m : SimplexCategoryᵒᵖ} {y z : (Δ[1] : SSet.{0}).obj m}
    (h : ∀ j, stdSimplex.asOrderHom y j = stdSimplex.asOrderHom z j) : y = z := by
  apply stdSimplex.objEquiv.injective
  ext j
  exact congrArg Fin.val (h j)

/-- Every vertex of a simplex of the horn `Λ[1, 1]` (the vertex `1` of `Δ¹`) is `1`. -/
theorem horn_one_one_asOrderHom {m : SimplexCategoryᵒᵖ} (x : (Λ[1, 1] : SSet.{0}).obj m)
    (j : Fin (m.unop.len + 1)) : stdSimplex.asOrderHom x.1 j = 1 := by
  have hx := x.2
  rw [mem_horn_iff] at hx
  by_contra h
  have h2 : ∀ a : Fin 2, a ≠ 1 → a = 0 := by decide
  have h3 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  refine hx (Set.eq_univ_of_forall fun k ↦ ?_)
  rcases h3 k with rfl | rfl
  · exact Or.inl ⟨j, h2 _ h⟩
  · exact Or.inr rfl

/-- `π : W → Δ¹ × Δ⁰` has no lift against the horn `Λ[1, 1] ⊂ Δ¹`: the horn at the vertex
`(1, false)`, over `Δ¹ ≅ Δ¹ × Δ⁰`, has no filler, since an edge of `W` ending at `(1, false)`
lies in `{1} × D`. -/
theorem sheetTotal_not_hasLiftingProperty :
    ¬ HasLiftingProperty (horn.{0} 1 1).ι sheetTotal.hom := fun hL ↦ by
  have w : (stdSimplex.isTerminalObj₀.from _ ≫ sheetFalseVertex) ≫ sheetTotal.hom =
      (horn.{0} 1 1).ι ≫ lift (𝟙 (Δ[1] : SSet.{0})) (stdSimplex.isTerminalObj₀.from _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have e1 : sheetFalseVertex ≫ sheetTotal.hom ≫ fst _ _ =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 := by
      rw [← Category.assoc, sheetFalseVertex_hom, Category.id_comp, lift_fst]
    simp only [Category.assoc]
    rw [e1, lift_fst, Category.comp_id, ← Category.assoc]
    ext m x
    exact stdSimplex_one_obj_ext fun j ↦
      (asOrderHom_δ_zero_app m _ j).trans (horn_one_one_asOrderHom x j).symm
  let sq : CommSq _ _ _ _ := ⟨w⟩
  have hmem : (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ∈ (horn.{0} 1 1).obj _ :=
    (mem_horn_iff_notMem_range _ 1).2 ⟨0, by decide, fun ⟨z, hz⟩ ↦ by
      have : (1 : Fin 2) = 0 := hz
      exact absurd this (by decide)⟩
  let g : (Δ[1] : SSet.{0}) ⟶ discreteSSet Bool := sq.lift ≫ sheetSubcomplex.ι ≫ snd _ _
  have hg1 : g.app _ (stdSimplex.obj₀Equiv.symm 1) = false :=
    congrArg (fun φ : (Λ[1, 1] : SSet.{0}) ⟶ sheetTotal.left ↦
      (φ ≫ sheetSubcomplex.ι ≫ snd _ _).app _
      (⟨_, hmem⟩ : (Λ[1, 1] : SSet.{0}) _⦋0⦌)) sq.fac_left
  let y : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objMk.{0} (n := ⦋1⦌) (m := op ⦋1⦌) OrderHom.id
  have hc : g.app _ y = g.app _ (stdSimplex.obj₀Equiv.symm 1) := by
    rw [app_stdSimplex_discrete, app_stdSimplex_discrete]
  have hb : (sq.lift.app _ y).1.1 = y :=
    congrArg (fun φ : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) ⊗ Δ[0] ↦ (φ ≫ fst _ _).app _ y)
      sq.fac_right
  rcases (sq.lift.app _ y).2 with h | h
  · have h' : g.app _ y = true := h
    rw [hc, hg1] at h'
    exact Bool.false_ne_true h'
  · have h0 := h 0
    rw [hb] at h0
    exact absurd h0 (by decide)

open modelCategoryQuillen in
/-- `π : W → Δ¹ × Δ⁰` is not a Kan fibration: the Kan-fibration condition of 5.3.16 (not quoted
here) fails at `A = Δ⁰`, read through `Δ¹ ≅ Δ¹ × Δ⁰` (not proved here) (that this makes the arrow of
`Hom(Δ⁰, S)` given by `W` non-invertible is the source's 5.3.16, not proved here). -/
theorem sheetTotal_not_fibration : ¬ HomotopicalAlgebra.Fibration sheetTotal.hom := fun h ↦
  sheetTotal_not_hasLiftingProperty ((fibration_iff _).1 h _ (horn_ι_mem_J 1 1))

end SSet.ObjectClassifierEquivSanity
