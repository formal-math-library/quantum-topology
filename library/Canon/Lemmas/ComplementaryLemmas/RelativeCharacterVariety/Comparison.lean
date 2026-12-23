/-
The relative character variety of a marked surface is its discrete model.
-/
import Canon.Lemmas.ComplementaryLemmas.RelativeCharacterVariety.EdgePaths
import Canon.Skein.CharacterVariety.Relative.DiscreteModel

/-!
# The comparison with discrete models is an isomorphism

A representation of a finite presentation of the fundamental groupoid of a marked surface extends to
the whole groupoid: each point is joined to a chosen one by a leg, with trivial value.  Up to a
change of gauge this is inverse to the restriction, so it is so on invariant functions.

## Main results

* `ComplementaryLemmas.SurfacePresentation.bijective_restriction`: `Ψ_P` is an isomorphism of algebras of
  functions.
* `ComplementaryLemmas.SurfacePresentation.bijective_comparisonMap`: `Ψ_P` is bijective on points.
-/

noncomputable section

universe u v

open Set unitInterval CategoryTheory MvPolynomial Matrix.SpecialLinearGroup
open scoped MatrixGroups TensorProduct

namespace ComplementaryLemmas.SurfacePresentation

open RelativeCharacter

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type u} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} (P : SurfacePresentation S)

/-- A chosen point as an object of the free groupoid. -/
def vertex (v : P.V) : P.Word :=
  ⟨v⟩

/-- A generator as a word. -/
def letter (β : P.Generator) : P.vertex β.1 ⟶ P.vertex β.2.1 :=
  (Quiver.FreeGroupoid.of (PathQuiver P.V P.G)).map β.2.2

theorem map_letter (β : P.Generator) : (pathFunctor P.V P.G).map (P.letter β) = β.2.2.1 :=
  Category.id_comp _

section Words

variable {M : Type*} [Group M] {ρ : P.Generator → M}

theorem groupValue_letter (β : P.Generator) :
    groupValue (P.wordFunctor ρ) (P.letter β) = ρ β :=
  mul_one (ρ β)

/-- Words with the same value in the fundamental groupoid have the same value in a group, when the
values of the generators satisfy the relations. -/
theorem groupValue_eq_of_map_eq (hρ : ∀ v w, ∀ R ∈ P.RL v w, groupValue (P.wordFunctor ρ) R = 1)
    {v w : P.Word} {R R' : v ⟶ w} (h : (pathFunctor P.V P.G).map R = (pathFunctor P.V P.G).map R') :
    groupValue (P.wordFunctor ρ) R = groupValue (P.wordFunctor ρ) R' := by
  have hker : Subgroupoid.ker (pathFunctor P.V P.G) ≤ Subgroupoid.ker (P.wordFunctor ρ) := by
    rw [P.ker_eq, Subgroupoid.IsNormal.generatedNormal_le _ (Subgroupoid.ker_isNormal _)]
    exact fun v w R hR => (Subgroupoid.mem_ker_iff _ _).2 ⟨rfl, hρ v w R hR⟩
  have h1 : R ≫ Groupoid.inv R' ∈ (Subgroupoid.ker (pathFunctor P.V P.G)).arrows v v := by
    refine (Subgroupoid.mem_ker_iff _ _).2 ⟨rfl, ?_⟩
    rw [Functor.map_comp, h, ← Functor.map_comp, Groupoid.comp_inv]
    exact (pathFunctor P.V P.G).map_id v
  obtain ⟨_, h2⟩ := (Subgroupoid.mem_ker_iff _ _).1 ((Subgroupoid.le_iff _ _).1 hker h1)
  have h3 : groupValue (P.wordFunctor ρ) (R ≫ Groupoid.inv R') = 1 := h2
  rw [groupValue_comp, groupValue_inv, inv_mul_eq_one] at h3
  exact h3.symm

/-- A word that is a path along a boundary arc has trivial value. -/
theorem groupValue_eq_one (hρ : ∀ v w, ∀ R ∈ P.RL v w, groupValue (P.wordFunctor ρ) R = 1)
    {v w : P.V} (q : Path v.1 w.1) (hq : ∀ t, q t ∈ ⋃ a, range (S.edge a))
    {R : P.vertex v ⟶ P.vertex w} (h : (pathFunctor P.V P.G).map R =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q)) :
    groupValue (P.wordFunctor ρ) R = 1 := by
  obtain ⟨a, s, t, q', hx, hy, rfl⟩ := exists_eq_map_edge q hq
  obtain rfl : v = w := Subtype.ext <|
    (P.existsUnique_mem_edge a).unique ⟨v.2, s, hx.symm⟩ ⟨w.2, t, hy.symm⟩
  obtain rfl : s = t :=
    congrArg Prod.snd (S.injective (a₁ := (a, s)) (a₂ := (a, t)) (hx.symm.trans hy))
  have : ContractibleSpace I := Convex.contractibleSpace (convex_Icc (0 : ℝ) 1) ⟨0, by simp⟩
  have hq' : q'.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic q' (Path.refl _)
  have key : ∀ (x : F) (hx : x = S.edge a s), Path.Homotopic.Quotient.mk
      ((q'.map (S.edge a).continuous).cast hx hx) = Path.Homotopic.Quotient.mk (Path.refl x) := by
    rintro _ rfl
    exact Quotient.sound (hq'.map (S.edge a))
  refine (P.groupValue_eq_of_map_eq hρ (R' := 𝟙 _) ?_).trans (groupValue_id _ _)
  exact h.trans ((congrArg FundamentalGroupoid.fromPath (key _ hx)).trans
    ((pathFunctor P.V P.G).map_id _).symm)

/-- The words change under a change of gauge like the generators. -/
theorem groupValue_conj (g : P.V → M) {v w : P.Word} (R : v ⟶ w) :
    groupValue (P.wordFunctor fun β => g β.2.1 * ρ β * (g β.1)⁻¹) R =
      g w.as * groupValue (P.wordFunctor ρ) R * (g v.as)⁻¹ := by
  let Φ : P.Word ⥤ SingleObj M :=
    { obj := fun _ => SingleObj.star _
      map := fun {v w} R => (g w.as * groupValue (P.wordFunctor ρ) R * (g v.as)⁻¹ : M)
      map_id := fun v => by
        refine (congrArg (g v.as * · * (g v.as)⁻¹) (groupValue_id _ v)).trans ?_
        exact (congrArg (· * (g v.as)⁻¹) (mul_one (g v.as))).trans (mul_inv_cancel (g v.as))
      map_comp := fun {u v w} R R' => by
        refine (congrArg (g w.as * · * (g u.as)⁻¹) (groupValue_comp _ R R')).trans ?_
        change _ = g w.as * groupValue (P.wordFunctor ρ) R' * (g v.as)⁻¹ *
          (g v.as * groupValue (P.wordFunctor ρ) R * (g u.as)⁻¹)
        group }
  refine P.groupValue_wordFunctor (ρ := fun β => g β.2.1 * ρ β * (g β.1)⁻¹) Φ (fun {v w} β => ?_) R
  exact congrArg (g w * · * (g v)⁻¹) (mul_one (ρ ⟨v, w, β⟩))

end Words

/-- Every point is joined to one of the chosen points, inside the arcs if it lies on one. -/
theorem exists_basePath : ∃ (e : F → P.V) (p : ∀ x, Path (e x).1 x),
    ∀ x ∈ ⋃ a, range (S.edge a), ∀ t, p x t ∈ ⋃ a, range (S.edge a) := by
  have : ContractibleSpace I := Convex.contractibleSpace (convex_Icc (0 : ℝ) 1) ⟨0, by simp⟩
  have h : ∀ x, ∃ (v : P.V) (p : Path v.1 x), x ∈ ⋃ a, range (S.edge a) →
      ∀ t, p t ∈ ⋃ a, range (S.edge a) := fun x => by
    by_cases hx : x ∈ ⋃ a, range (S.edge a)
    · obtain ⟨a, s, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨_, ⟨hv, t, rfl⟩, -⟩ := P.existsUnique_mem_edge a
      obtain ⟨q⟩ : Joined t s := PathConnectedSpace.joined _ _
      exact ⟨⟨_, hv⟩, q.map (S.edge a).continuous, fun _ t => mem_iUnion.2 ⟨a, q t, rfl⟩⟩
    · obtain ⟨v, hv, ⟨p⟩⟩ := P.exists_joined x
      exact ⟨⟨v, hv⟩, p, fun h => (hx h).elim⟩
  choose e p hp using h
  exact ⟨e, p, hp⟩

/-- Paths from the chosen points to all points, and words for the paths between chosen points that
they give. -/
structure Spider where
  foot : F → P.V
  leg (x : F) : Path (foot x).1 x
  leg_mem : ∀ x ∈ ⋃ a, range (S.edge a), ∀ t, leg x t ∈ ⋃ a, range (S.edge a)
  word {x y : FundamentalGroupoid F} (f : x ⟶ y) : P.vertex (foot x.as) ⟶ P.vertex (foot y.as)
  map_word {x y : FundamentalGroupoid F} (f : x ⟶ y) : (pathFunctor P.V P.G).map (word f) =
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (leg x.as)) ≫ f ≫
      Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (leg y.as)))

instance : Nonempty P.Spider := by
  obtain ⟨e, p, hp⟩ := P.exists_basePath
  have h := fun (x y : FundamentalGroupoid F) (f : x ⟶ y) =>
    P.full.map_surjective (X := P.vertex (e x.as)) (Y := P.vertex (e y.as))
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p x.as)) ≫ f ≫
        Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p y.as))))
  choose W hW using h
  exact ⟨⟨e, p, hp, fun f => W _ _ f, fun f => hW _ _ f⟩⟩

namespace Spider

variable {P} (B : P.Spider) {M : Type*} [Group M] {ρ : P.Generator → M}
  (hρ : ∀ v w, ∀ R ∈ P.RL v w, groupValue (P.wordFunctor ρ) R = 1)

/-- The representation of the fundamental groupoid with given values of the generators and with
trivial values of the legs. -/
def extension : FundamentalGroupoid F ⥤ SingleObj M where
  obj _ := SingleObj.star _
  map f := (groupValue (P.wordFunctor ρ) (B.word f) : M)
  map_id x := by
    refine (P.groupValue_eq_of_map_eq hρ (R' := 𝟙 _) ?_).trans (groupValue_id _ _)
    rw [B.map_word, Category.id_comp, Groupoid.comp_inv]
    exact ((pathFunctor P.V P.G).map_id _).symm
  map_comp f g := by
    refine (P.groupValue_eq_of_map_eq hρ (R' := B.word f ≫ B.word g) ?_).trans
      (groupValue_comp _ _ _)
    have key : ∀ {u v w x y z : FundamentalGroupoid F} (a : u ⟶ x) (f : x ⟶ y) (b : v ⟶ y)
        (g : y ⟶ z) (c : w ⟶ z), a ≫ (f ≫ g) ≫ Groupoid.inv c =
          (a ≫ f ≫ Groupoid.inv b) ≫ b ≫ g ≫ Groupoid.inv c := fun a f b g c => by
      simp only [Category.assoc, Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc]
    rw [Functor.map_comp, B.map_word, B.map_word, B.map_word]
    exact key _ _ _ _ _

/-- The values of the representation. -/
theorem groupValue_extension {x y : FundamentalGroupoid F} (f : x ⟶ y) :
    groupValue (B.extension hρ) f = groupValue (P.wordFunctor ρ) (B.word f) :=
  rfl

/-- The representation is trivial along the arcs. -/
theorem extension_path {x y : F} (q : Path x y) (hq : ∀ t, q t ∈ ⋃ a, range (S.edge a)) :
    groupValue (B.extension hρ) (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q)) =
      1 := by
  have hx : x ∈ ⋃ a, range (S.edge a) := by simpa only [Path.source] using hq 0
  have hy : y ∈ ⋃ a, range (S.edge a) := by simpa only [Path.target] using hq 1
  refine P.groupValue_eq_one hρ ((B.leg x).trans (q.trans (B.leg y).symm)) (range_subset_iff.1 ?_)
    (B.map_word _)
  rw [Path.trans_range, Path.trans_range, Path.symm_range]
  exact union_subset (range_subset_iff.2 (B.leg_mem x hx))
    (union_subset (range_subset_iff.2 hq) (range_subset_iff.2 (B.leg_mem y hy)))

/-- On the generators the representation has the given values, up to a change of gauge. -/
theorem exists_groupValue_extension :
    ∃ g : P.V → M, (∀ v : P.V, v.1 ∈ ⋃ a, range (S.edge a) → g v = 1) ∧
      ∀ β : P.Generator, groupValue (B.extension hρ) β.2.2.1 = g β.2.1 * ρ β * (g β.1)⁻¹ := by
  have h := fun v : P.V => P.full.map_surjective (X := P.vertex (B.foot v.1)) (Y := P.vertex v)
    (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (B.leg v.1)))
  choose R hR using h
  refine ⟨fun v => (groupValue (P.wordFunctor ρ) (R v))⁻¹, fun v hv =>
    inv_eq_one.2 (P.groupValue_eq_one hρ (B.leg v.1) (B.leg_mem v.1 hv) (hR v)), fun β => ?_⟩
  have key : ∀ {u v w x : FundamentalGroupoid F} {a a' : u ⟶ v} {b b' : v ⟶ w} {c c' : x ⟶ w},
      a = a' → b = b' → c = c' → a ≫ b ≫ Groupoid.inv c = a' ≫ b' ≫ Groupoid.inv c' := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl
    rfl
  have h1 := P.groupValue_eq_of_map_eq hρ (R := B.word β.2.2.1)
    (R' := R β.1 ≫ P.letter β ≫ Groupoid.inv (R β.2.1)) (by
      rw [Functor.map_comp, Functor.map_comp, Groupoid.inv_eq_inv (R β.2.1), Functor.map_inv,
        ← Groupoid.inv_eq_inv]
      exact (B.map_word _).trans (key (hR _).symm (P.map_letter β).symm (hR _).symm))
  rw [groupValue_comp, groupValue_comp, groupValue_inv, groupValue_letter] at h1
  rw [inv_inv]
  exact h1

end Spider

section Ring

variable {k : Type v} [Field k] {T : Type*} [CommRing T] [Algebra k T]

variable (k) in
/-- The matrices `M(β)` satisfy the relations. -/
theorem groupValue_matrix (v w : P.Word) (R : v ⟶ w) (hR : R ∈ P.RL v w) :
    groupValue (P.wordFunctor (P.matrix k)) R = 1 := by
  have h := P.map_groupValue_wordFunctor
    (Matrix.SpecialLinearGroup.map (S := P.RepresentationRing k)
      (Ideal.Quotient.mk (P.relationIdeal k))) (P.freeMatrix k) R
  have h1 (i j : Fin 2) : Ideal.Quotient.mk (P.relationIdeal k)
      ((groupValue (P.wordFunctor (P.freeMatrix k)) R).1 i j - (1 : Matrix _ _ _) i j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨v, w, R, hR, i, j, rfl⟩)
  refine h.symm.trans (Subtype.ext (Matrix.ext fun i j => ?_))
  have h2 := h1 i j
  rw [map_sub, sub_eq_zero] at h2
  refine h2.trans ?_
  rw [Matrix.one_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
  split_ifs
  exacts [map_one _, map_zero _]

theorem map_ofMatrices {ρ : P.Generator → SL(2, T)}
    (hρ : ∀ v w, ∀ R ∈ P.RL v w, groupValue (P.wordFunctor ρ) R = 1) (β : P.Generator) :
    Matrix.SpecialLinearGroup.map (P.ofMatrices k ρ hρ).toRingHom (P.matrix k β) = ρ β := by
  ext i j
  exact aeval_X _ _

/-- A point of the discrete representation space is determined by its matrices. -/
theorem point_eq {φ φ' : P.RepresentationRing k →ₐ[k] T}
    (h : ∀ β, Matrix.SpecialLinearGroup.map φ.toRingHom (P.matrix k β) =
      Matrix.SpecialLinearGroup.map φ'.toRingHom (P.matrix k β)) : φ = φ' := by
  refine Ideal.Quotient.algHom_ext _ (Ideal.Quotient.algHom_ext _ (algHom_ext ?_))
  rintro ⟨β, i, j⟩
  exact congrFun (congrFun (congrArg Subtype.val (h β)) i) j

variable {P} (B : P.Spider)

variable (k) in
/-- The extension of representations, on functions. -/
def Spider.retraction : S.RepresentationCoordinateRing k →ₐ[k] P.RepresentationRing k :=
  representationPoint (B.extension (P.groupValue_matrix k)) fun _ _ q hq => B.extension_path _ q hq

theorem Spider.pointMatrix_retraction {x y : FundamentalGroupoid F} (f : x ⟶ y) :
    pointMatrix (B.retraction k) f = groupValue (P.wordFunctor (P.matrix k)) (B.word f) :=
  pointMatrix_representationPoint (S := S) (k := k) (B.extension (P.groupValue_matrix k))
    (fun _ _ q hq => B.extension_path _ q hq) f

theorem Spider.pointMatrix_comp_retraction (φ : P.RepresentationRing k →ₐ[k] T)
    {x y : FundamentalGroupoid F} (f : x ⟶ y) : pointMatrix (φ.comp (B.retraction k)) f =
      groupValue (P.wordFunctor fun β => Matrix.SpecialLinearGroup.map φ.toRingHom (P.matrix k β))
        (B.word f) := by
  rw [← P.map_groupValue_wordFunctor, ← B.pointMatrix_retraction]
  rfl

/-- Going to the extension of the restriction changes the gauge. -/
theorem Spider.retraction_restriction {f : P.RepresentationRing k} (hf : f ∈ P.characterRing k) :
    B.retraction k (P.restriction k f) = f := by
  obtain ⟨g, hg, h⟩ := B.exists_groupValue_extension (P.groupValue_matrix k)
  refine hf (P.RepresentationRing k) (AlgHom.id k _) ((B.retraction k).comp (P.restriction k)) g hg
    fun β => ?_
  rw [map_restriction, B.pointMatrix_retraction]
  exact h β

/-- Going to the restriction of the extension changes the gauge. -/
theorem Spider.restriction_retraction {f : S.RepresentationCoordinateRing k}
    (hf : f ∈ characterCoordinateRing k S) : P.restriction k (B.retraction k f) = f := by
  let U := pointRepresentation (AlgHom.id k (S.RepresentationCoordinateRing k))
  let g : F → SL(2, S.RepresentationCoordinateRing k) := fun x =>
    (groupValue U (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (B.leg x))))⁻¹
  have hg : ∀ a t, g (S.edge a t) = 1 := fun a t =>
    inv_eq_one.2 (Subtype.ext (S.map_representationCoordinateRing_path _ _
      (B.leg_mem _ (mem_iUnion.2 ⟨a, t, rfl⟩))))
  have h : (P.restriction k).comp (B.retraction k) = gaugeChange g hg (AlgHom.id k _) := by
    refine algHom_eq fun {x y} f => ?_
    rw [B.pointMatrix_comp_retraction, pointMatrix_gaugeChange, inv_inv]
    have h1 : (fun β => Matrix.SpecialLinearGroup.map (P.restriction k).toRingHom (P.matrix k β)) =
        fun β => groupValue U β.2.2.1 := funext fun β => P.map_restriction (AlgHom.id k _) β
    rw [h1, P.groupValue_wordFunctor (ρ := fun β => groupValue U β.2.2.1)
      (pathFunctor P.V P.G ⋙ U) fun β => congrArg U.map (Category.id_comp _)]
    have h2 : ∀ {u v w z : FundamentalGroupoid F} (a : u ⟶ v) (b : v ⟶ w) (c : z ⟶ w),
        groupValue U (a ≫ b ≫ Groupoid.inv c) =
          (groupValue U c)⁻¹ * groupValue U b * groupValue U a := fun a b c => by
      rw [groupValue_comp, groupValue_comp, groupValue_inv]
    exact (congrArg U.map (B.map_word f)).trans (h2 _ f _)
  exact (DFunLike.congr_fun h f).trans (gaugeChange_apply_of_mem g hg _ hf)

/-- The extension takes invariant functions to invariant functions. -/
theorem Spider.retraction_mem {f : S.RepresentationCoordinateRing k}
    (hf : f ∈ characterCoordinateRing k S) : B.retraction k f ∈ P.characterRing k := by
  intro T _ _ φ φ' g hg h
  have hg' : ∀ a t, g (B.foot (S.edge a t)) = 1 := fun a t => hg _ (by
    have := B.leg_mem _ (mem_iUnion.2 ⟨a, t, rfl⟩) 0
    rwa [Path.source] at this)
  have h' : φ'.comp (B.retraction k) =
      gaugeChange (fun x => g (B.foot x)) hg' (φ.comp (B.retraction k)) := by
    refine algHom_eq fun {x y} f => ?_
    rw [B.pointMatrix_comp_retraction, pointMatrix_gaugeChange, B.pointMatrix_comp_retraction]
    simp only [h]
    exact P.groupValue_conj g (B.word f)
  exact (DFunLike.congr_fun h' f).trans (gaugeChange_apply_of_mem _ hg' _ hf)

variable (P) (k) in
/-- **The comparison map is an isomorphism**: restriction to the generators identifies the invariant
functions on the discrete representation space with those on the representation space. -/
theorem bijective_restriction : BijOn (P.restriction k) (P.characterRing k)
    (characterCoordinateRing k S) := by
  obtain ⟨B⟩ : Nonempty P.Spider := inferInstance
  exact ⟨fun f hf => P.restriction_mem k hf,
    fun f hf f' hf' h => (B.retraction_restriction hf).symm.trans
      ((congrArg (B.retraction k) h).trans (B.retraction_restriction hf')),
    fun f hf => ⟨_, B.retraction_mem hf, B.restriction_retraction hf⟩⟩

variable (P) (k) in
/-- The comparison map is bijective on points. -/
theorem bijective_comparisonMap : Function.Bijective
    (ArcMarkedSurface.GroupoidGenerators.comparisonMap P : S.GaugeQuotient k → _) := by
  obtain ⟨B⟩ : Nonempty P.Spider := inferInstance
  constructor
  · intro x y h
    ext f
    have h' := DFunLike.congr_fun h ⟨B.retraction k f.1, B.retraction_mem f.2⟩
    have hf (z : S.GaugeQuotient k) : ArcMarkedSurface.GroupoidGenerators.comparisonMap P z
        ⟨B.retraction k f.1, B.retraction_mem f.2⟩ = z f :=
      congrArg z (Subtype.ext (B.restriction_retraction f.2))
    exact (hf x).symm.trans (h'.trans (hf y))
  · intro z
    refine ⟨z.comp (((B.retraction k).comp (characterCoordinateRing k S).val).codRestrict _ fun f =>
      B.retraction_mem f.2), ?_⟩
    ext f
    exact congrArg z (Subtype.ext (B.retraction_restriction f.2))

end Ring

end ComplementaryLemmas.SurfacePresentation
