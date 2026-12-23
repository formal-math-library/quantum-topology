import Canon.InfinityCat.CoCartesianSections
import Canon.InfinityCat.CoCartesian.Sanity
import Canon.InfinityCat.LocallyCoCartesianEdge
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.CoCartesianSections

/-!
# Tests for coCartesian sections

* A vertex of the coCartesian sections is a vertex `t` of the parameter and a coCartesian
  section over `g (-, t)`.
* For the identity of the base the only coCartesian section over `f` is `f`, and the coCartesian
  sections are the parameter simplicial set.
* For the nerve of a functor between categories the coCartesian sections over the nerve of a
  functor are the lifts that send all morphisms to coCartesian morphisms; over a point these
  are the functors that invert all morphisms, so that the identity of the nerve of the ordered
  set with two elements is not one, while a constant functor is one.
* For a coCartesian fibration the condition on all edges is the one of coCartesian edges in the
  pullback to each edge, and over the identity of the base with a point as parameter the
  vertices are the sections with that property.
* Evaluation and restriction are, on vertices, the value of a section and its composite.
* In every dimension: a map to the coCartesian sections is a family over the pullback of `g` with
  coCartesian edges at each vertex; the coCartesian sections of the identity are the parameter,
  and those of a pullback of the parameter are the pullback.
* For the collapse `{0, 1, 2} → {0, 1}` of the two larger elements, of its two sections exactly
  the one by the pushforward of `0` is coCartesian.
* Evaluation at an initial object is a trivial fibration onto the fibre; restriction is
  functorial and commutes with evaluation.
-/

namespace InfinityCat.CoCartesianSectionsSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

variable {X B T K K' : SSet.{u}}

/-- For the identity of the base, a map is a coCartesian section over `f` exactly when it is
`f`. -/
theorem isCoCartesianSection_id_iff (f s : K ⟶ B) :
    IsCoCartesianSection (𝟙 B) f s ↔ s = f :=
  ⟨fun h => (Category.comp_id s).symm.trans h.1,
    fun h => ⟨(Category.comp_id s).trans h, fun _ => isCoCartesianEdge_id _⟩⟩

/-- For the nerve of a functor `P`, the nerve of a functor `S` is a coCartesian section over
that of `F` exactly when it lifts `F` and sends every morphism to a coCartesian one. -/
theorem isCoCartesianSection_nerveMap_iff {C D A : Type u} [SmallCategory C] [SmallCategory D]
    [SmallCategory A] (P : C ⥤ D) (F : A ⥤ D) (S : A ⥤ C) :
    IsCoCartesianSection (nerveMap P) (nerveMap F) (nerveMap S) ↔
      nerveMap S ≫ nerveMap P = nerveMap F ∧ ∀ ⦃x y : A⦄ (φ : x ⟶ y),
        IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ (S.map φ)) := by
  refine and_congr_right fun _ => ⟨fun h x y φ => ?_, fun h e => ?_⟩
  · have h' := h (ComposableArrows.mk₁ φ)
    rwa [nerveMap_app_mk₁] at h'
  · obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    rw [nerveMap_app_mk₁]
    exact h φ

/-- Over the category with one morphism the coCartesian sections are the functors that send
every morphism to an isomorphism. -/
theorem isCoCartesianSection_star_iff {C A : Type u} [SmallCategory C] [SmallCategory A]
    (S : A ⥤ C) :
    IsCoCartesianSection (nerveMap (Functor.star C)) (nerveMap (Functor.star A)) (nerveMap S) ↔
      ∀ ⦃x y : A⦄ (φ : x ⟶ y), IsIso (S.map φ) := by
  rw [isCoCartesianSection_nerveMap_iff]
  constructor
  · intro h x y φ
    exact (CoCartesianSanity.isCoCartesianEdge_nerveMap_star_iff _).1 (h.2 φ)
  · intro h
    exact ⟨rfl, fun x y φ => (CoCartesianSanity.isCoCartesianEdge_nerveMap_star_iff _).2 (h φ)⟩

/-- The identity of an ordered set with two elements is not a coCartesian section over a
point. -/
theorem not_isCoCartesianSection_id :
    ¬ IsCoCartesianSection (nerveMap (Functor.star (Fin 2)))
      (nerveMap (Functor.star (Fin 2))) (nerveMap (𝟭 (Fin 2))) := by
  rw [isCoCartesianSection_star_iff]
  intro h
  have := h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact absurd (leOfHom (inv ((𝟭 (Fin 2)).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))))
    (by decide)

/-- A constant functor is a coCartesian section over a point. -/
theorem isCoCartesianSection_const (i : Fin 2) :
    IsCoCartesianSection (nerveMap (Functor.star (Fin 2)))
      (nerveMap (Functor.star (Fin 2))) (nerveMap ((Functor.const (Fin 2)).obj i)) := by
  rw [isCoCartesianSection_star_iff]
  intro x y φ
  exact inferInstanceAs (IsIso (𝟙 i))

/-- A vertex of `Fun(K, X) × T` is a coCartesian section exactly when its first component is a
coCartesian section over the restriction of `g` at the second. -/
theorem vertex_mem_coCartesianSections_iff (q : X ⟶ B) (g : K ⊗ T ⟶ B)
    (s : K ⟶ X) (t : T _⦋0⦌) :
    ((homVertexEquiv K X s, t) : ((ihom K).obj X ⊗ T) _⦋0⦌) ∈
        (coCartesianSections q g).obj (op ⦋0⦌) ↔
      IsCoCartesianSection q (lift (𝟙 K) (SSet.const t) ≫ g) s := by
  have hfun : (MonoidalClosed.curry g).app _ t =
      homVertexEquiv K B (lift (𝟙 K) (SSet.const t) ≫ g) := by
    apply (homVertexEquiv K B).symm.injective
    rw [Equiv.symm_apply_apply, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry]
  refine and_congr ?_ ?_
  · change ((ihom K).map q).app _ (homVertexEquiv K X s) = (MonoidalClosed.curry g).app _ t ↔ _
    rw [hfun, show ((ihom K).map q).app _ (homVertexEquiv K X s) = homVertexEquiv K B (s ≫ q)
      from rfl, (homVertexEquiv K B).injective.eq_iff]
  · rw [vertex_mem_fullSubcomplex_iff]
    change (∀ e, IsCoCartesianEdge q (((homVertexEquiv K X).symm (homVertexEquiv K X s)).app _ e))
      ↔ _
    rw [Equiv.symm_apply_apply]

/-- For the identity of the base the coCartesian sections are the parameter simplicial set:
there is exactly one vertex over each of its vertices. -/
theorem existsUnique_vertex_id (g : K ⊗ T ⟶ B) (t : T _⦋0⦌) :
    ∃! x : (coCartesianSections (𝟙 B) g : SSet.{u}) _⦋0⦌,
      (coCartesianSectionsProj (𝟙 B) g).app _ x = t := by
  refine ⟨⟨(homVertexEquiv K B (lift (𝟙 K) (SSet.const t) ≫ g), t),
    (vertex_mem_coCartesianSections_iff _ g _ t).2 ((isCoCartesianSection_id_iff _ _).2 rfl)⟩,
    rfl, fun x hx => ?_⟩
  obtain ⟨⟨s, t'⟩, hm⟩ := x
  obtain rfl : t' = t := hx
  obtain ⟨s, rfl⟩ := (homVertexEquiv K B).surjective s
  obtain rfl := (isCoCartesianSection_id_iff _ _).1
    ((vertex_mem_coCartesianSections_iff _ g s t').1 hm)
  rfl

/-- For a coCartesian fibration an edge is coCartesian exactly when it is so in the pullback
along its image. -/
theorem isCoCartesianEdge_iff_isLocally {q : X ⟶ B} (hq : IsCoCartesianFibration q)
    (e : X _⦋1⦌) : IsCoCartesianEdge q e ↔ IsLocallyCoCartesianEdge q e := by
  have sq := IsPullback.of_hasPullback q (SSet.yonedaEquiv.symm (q.app _ e))
  have he : (Limits.pullback.fst q _).app _ (edgeOverImage q e) = e := by
    rw [edgeOverImage, ← SSet.yonedaEquiv_comp, Limits.pullback.lift_fst, Equiv.apply_symm_apply]
  conv_lhs => rw [← he]
  exact Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _

/-- A coCartesian section of a coCartesian fibration is a lift that takes every edge to an edge
that is coCartesian in the pullback to its image: all edges are marked. -/
theorem isCoCartesianSection_iff_forall_isLocally {q : X ⟶ B} (hq : IsCoCartesianFibration q)
    (f : K ⟶ B) (s : K ⟶ X) :
    IsCoCartesianSection q f s ↔
      s ≫ q = f ∧ ∀ e : K _⦋1⦌, IsLocallyCoCartesianEdge q (s.app _ e) :=
  and_congr_right fun _ => forall_congr' fun _ => isCoCartesianEdge_iff_isLocally hq _

/-- Over the identity of the base, with a point as parameter, the vertices of the coCartesian
sections of a coCartesian fibration are its sections with all edges coCartesian in the pullback
to their image. -/
theorem vertex_mem_coCartesianSections_point_iff {q : X ⟶ B} (hq : IsCoCartesianFibration q)
    (s : B ⟶ X) (t : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ((homVertexEquiv B X s, t) : ((ihom B).obj X ⊗ Δ[0]) _⦋0⦌) ∈
        (coCartesianSections q (fst B Δ[0])).obj (op ⦋0⦌) ↔
      s ≫ q = 𝟙 B ∧ ∀ e : B _⦋1⦌, IsLocallyCoCartesianEdge q (s.app _ e) := by
  rw [vertex_mem_coCartesianSections_iff, lift_fst]
  exact isCoCartesianSection_iff_forall_isLocally hq _ _

/-- The value at `k` of a vertex of the coCartesian sections is the value of its section. -/
theorem coCartesianSectionsEval_vertex (q : X ⟶ B) (g : K ⊗ T ⟶ B) (k : K _⦋0⦌)
    (x : (coCartesianSections q g : SSet.{u}) _⦋0⦌) :
    (coCartesianSectionsEval q g k).app _ x =
      ((homVertexEquiv K X).symm x.1.1).app _ k := by
  have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((coCartesianSections q g).ι ≫ fst _ _) x
  rw [show x.1.1 = ((coCartesianSections q g).ι ≫ fst _ _).app _ x from rfl, h,
    coCartesianSectionsEval, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  congr 1
  refine Prod.ext ?_ ?_
  · change (SSet.const k : (coCartesianSections q g : SSet.{u}) ⟶ K).app _ x = k
    simp
  · change x = (coCartesianSections q g : SSet.{u}).map _ x
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
      congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]

/-- Restriction along `a` sends a section to its composite with `a`, over the same parameter. -/
theorem coCartesianSectionsRestrict_vertex (q : X ⟶ B) (g : K ⊗ T ⟶ B) (a : K' ⟶ K)
    (x : (coCartesianSections q g : SSet.{u}) _⦋0⦌) :
    ((coCartesianSectionsRestrict q g a).app _ x).1 =
      ((homVertexEquiv K' X (a ≫ (homVertexEquiv K X).symm x.1.1), x.1.2) :
        ((ihom K').obj X ⊗ T) _⦋0⦌) := by
  refine Prod.ext ?_ rfl
  exact ((homVertexEquiv K' X).eq_symm_apply.1
    (homVertexEquiv_symm_pre_app a x.1.1).symm).symm

/-! ### All dimensions -/

variable {L T' : SSet.{u}}

/-- A map to the coCartesian sections is a map `c` to the parameter with a family over the
pullback of `g` along `c` whose member at each vertex is a coCartesian section. -/
theorem existsUnique_hom_iff (q : X ⟶ B) (g : K ⊗ T ⟶ B) (l : K ⊗ L ⟶ X) (c : L ⟶ T) :
    (∃! h : L ⟶ (coCartesianSections q g : SSet.{u}),
        MonoidalClosed.uncurry (h ≫ (coCartesianSections q g).ι ≫ fst _ _) = l ∧
          h ≫ coCartesianSectionsProj q g = c) ↔
      l ≫ q = K ◁ c ≫ g ∧ ∀ y : L _⦋0⦌,
        IsCoCartesianSection q (lift (𝟙 K) (SSet.const (c.app _ y)) ≫ g)
          (lift (𝟙 K) (SSet.const y) ≫ l) := by
  constructor
  · rintro ⟨h, ⟨rfl, rfl⟩, -⟩
    refine ⟨uncurry_coCartesianSections_comp h, fun y => ⟨?_, fun e => ?_⟩⟩
    · rw [Category.assoc, uncurry_coCartesianSections_comp, ← Category.assoc, lift_whiskerLeft]
      refine congrArg (· ≫ g) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      rw [lift_snd, lift_snd]
      exact SSet.const_comp _ _
    · rw [NatTrans.comp_app_apply, lift_id_const_app_one]
      exact isCoCartesianEdge_uncurry_coCartesianSections h e y
  · rintro ⟨hq, hy⟩
    obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianSections l c hq fun e y => by
      have := (hy y).2 e
      rwa [NatTrans.comp_app_apply, lift_id_const_app_one] at this
    exact ⟨h, ⟨h₁, h₂⟩, fun h' hh' => coCartesianSections_hom_ext (hh'.1.trans h₁.symm)
      (hh'.2.trans h₂.symm)⟩

/-- With a point as parameter and the identity of the base, a map to the coCartesian sections is a
family of sections of `q` whose member at each vertex is coCartesian: in every dimension the
coCartesian sections are the full simplicial subset of the sections that they span. -/
theorem existsUnique_hom_point_iff (q : X ⟶ B) (l : B ⊗ L ⟶ X) :
    (∃! h : L ⟶ (coCartesianSections q (fst B (Δ[0] : SSet.{u})) : SSet.{u}),
        MonoidalClosed.uncurry (h ≫ (coCartesianSections q (fst B Δ[0])).ι ≫ fst _ _) = l) ↔
      l ≫ q = fst B L ∧ ∀ y : L _⦋0⦌,
        IsCoCartesianSection q (𝟙 B) (lift (𝟙 B) (SSet.const y) ≫ l) := by
  have hu : ∀ c c' : L ⟶ (Δ[0] : SSet.{u}), c = c' :=
    fun c c' => stdSimplex.isTerminalObj₀.hom_ext c c'
  have h := existsUnique_hom_iff q (fst B (Δ[0] : SSet.{u})) l
    (stdSimplex.isTerminalObj₀.from L)
  simp only [whiskerLeft_fst, lift_fst] at h
  refine Iff.trans ?_ h
  exact existsUnique_congr fun _ => (and_iff_left (hu _ _)).symm

/-- The coCartesian sections of the identity of the base are the parameter, in every
dimension. -/
theorem isIso_proj_id (g : K ⊗ T ⟶ B) : IsIso (coCartesianSectionsProj (𝟙 B) g) := by
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianSections (q := 𝟙 B) (g := g) g (𝟙 T) (by simp)
    fun _ _ => isCoCartesianEdge_id _
  refine ⟨h, coCartesianSections_hom_ext ?_ ?_, h₂⟩
  · have h' := uncurry_coCartesianSections_comp (𝟙 (coCartesianSections (𝟙 B) g : SSet.{u}))
    rw [Category.comp_id, Category.id_comp, Category.id_comp] at h'
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, h₁, Category.id_comp]
    exact h'.symm
  · rw [Category.assoc, h₂]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Over a constant family indexed by the maps `K ⟶ B` there is exactly one section of the
identity at each index: the projection is to the index, not to the section. -/
theorem isIso_proj_constantFamily (f : K ⟶ B) :
    IsIso (coCartesianSectionsProj (𝟙 B) (fst K ((ihom K).obj B) ≫ f)) :=
  isIso_proj_id _

/-- The coCartesian sections over a pullback of the parameter are the pullback: the fibre over a
vertex `t` is the simplicial set of coCartesian sections over `g (-, t)`, with no parameter. -/
theorem exists_isPullback_proj (q : X ⟶ B) (g : K ⊗ T ⟶ B) (b : T' ⟶ T) :
    ∃ ρ : (coCartesianSections q (K ◁ b ≫ g) : SSet.{u}) ⟶ coCartesianSections q g,
      MonoidalClosed.uncurry (ρ ≫ (coCartesianSections q g).ι ≫ fst _ _) =
          MonoidalClosed.uncurry ((coCartesianSections q (K ◁ b ≫ g)).ι ≫ fst _ _) ∧
        IsPullback ρ (coCartesianSectionsProj q (K ◁ b ≫ g)) (coCartesianSectionsProj q g) b := by
  have hk := uncurry_coCartesianSections_comp
    (𝟙 (coCartesianSections q (K ◁ b ≫ g) : SSet.{u}))
  rw [Category.id_comp, Category.id_comp, ← whiskerLeft_comp_assoc] at hk
  obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_hom_coCartesianSections _ _ hk fun e y => by
    have := isCoCartesianEdge_uncurry_coCartesianSections
      (𝟙 (coCartesianSections q (K ◁ b ≫ g) : SSet.{u})) e y
    rwa [Category.id_comp] at this
  refine ⟨ρ, hρ₁, IsPullback.of_isLimit' ⟨hρ₂⟩
    (Limits.PullbackCone.isLimitAux' _ fun s => ?_)⟩
  have hs : MonoidalClosed.uncurry (s.fst ≫ (coCartesianSections q g).ι ≫ fst _ _) ≫ q =
      K ◁ s.snd ≫ K ◁ b ≫ g := by
    rw [uncurry_coCartesianSections_comp]
    exact (congrArg (fun z => K ◁ z ≫ g) s.condition).trans (whiskerLeft_comp_assoc _ _ _ _)
  have hd := exists_hom_coCartesianSections _ _ hs fun e y =>
    isCoCartesianEdge_uncurry_coCartesianSections s.fst e y
  have key : ∀ (m : s.pt ⟶ (coCartesianSections q (K ◁ b ≫ g) : SSet.{u})), m ≫ ρ = s.fst →
      MonoidalClosed.uncurry (m ≫ (coCartesianSections q (K ◁ b ≫ g)).ι ≫ fst _ _) =
        MonoidalClosed.uncurry (s.fst ≫ (coCartesianSections q g).ι ≫ fst _ _) := fun m hm => by
    rw [← hm, Category.assoc, MonoidalClosed.uncurry_natural_left m,
      MonoidalClosed.uncurry_natural_left m, hρ₁]
  refine ⟨hd.choose, coCartesianSections_hom_ext ?_ ?_, hd.choose_spec.2, fun {m} hm₁ hm₂ =>
    coCartesianSections_hom_ext ?_ (hm₂.trans hd.choose_spec.2.symm)⟩
  · change MonoidalClosed.uncurry ((hd.choose ≫ ρ) ≫ _) = _
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hρ₁,
      ← MonoidalClosed.uncurry_natural_left, hd.choose_spec.1]
  · change (hd.choose ≫ ρ) ≫ _ = _
    rw [Category.assoc, hρ₂]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b) hd.choose_spec.2).trans s.condition.symm)
  · exact (key m hm₁).trans hd.choose_spec.1.symm

/-! ### A fibration over the ordered set with two elements -/

/-- The collapse of `1` and `2` to `1`: the fibres are a point and an arrow. -/
theorem monotone_collapse : Monotone (![0, 1, 1] : Fin 3 → Fin 2) := by
  unfold Monotone
  decide

/-- The sections of the collapse are `(0, 1)` and `(0, 2)`; only the first, whose arrow is the
pushforward of `0`, is coCartesian. -/
theorem isCoCartesianSection_collapse_iff {s : Fin 2 → Fin 3} (hs : Monotone s)
    (h : ∀ i, (![0, 1, 1] : Fin 3 → Fin 2) (s i) = i) :
    IsCoCartesianSection (nerveMap monotone_collapse.functor) (nerveMap (𝟭 (Fin 2)))
        (nerveMap hs.functor) ↔ s 1 = 1 := by
  have hover : nerveMap hs.functor ≫ nerveMap monotone_collapse.functor =
      nerveMap (𝟭 (Fin 2)) :=
    congrArg nerveMap (CategoryTheory.Functor.ext (F := hs.functor ⋙ monotone_collapse.functor)
      (G := 𝟭 (Fin 2)) h (fun _ _ _ => Subsingleton.elim _ _))
  rw [isCoCartesianSection_nerveMap_iff, and_iff_right hover]
  have h1 : (1 : Fin 3) ≤ s 1 := by
    have := h 1
    revert this
    generalize s 1 = j
    decide +revert
  have h0 : s 0 = 0 := by
    have := h 0
    revert this
    generalize s 0 = j
    decide +revert
  constructor
  · intro hc
    refine le_antisymm ((CoCartesianSanity.isCoCartesianEdge_nerveMap_monotone_iff _
      monotone_collapse (hs (show (0 : Fin 2) ≤ 1 by decide))).1
        (hc (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) 1 ?_ ?_) h1
    · rw [h0]
      decide
    · rw [h 1]
      decide
  · intro h2 x y φ
    refine (CoCartesianSanity.isCoCartesianEdge_nerveMap_monotone_iff _ monotone_collapse
      (hs (leOfHom φ))).2 fun z hxz hyz => ?_
    have hs' : ∀ w, s w = (![0, 1] : Fin 2 → Fin 3) w := fun w => by
      fin_cases w <;> assumption
    have hxy := leOfHom φ
    rw [hs'] at hxz hyz ⊢
    revert hxz hyz hxy
    decide +revert

/-- The section `(0, 1)` is a vertex of the coCartesian sections over the base with a point as
parameter, and the section `(0, 2)` is none. -/
theorem collapse_pushforward_mem_and_other_notMem :
    (((homVertexEquiv _ _ (nerveMap (show Monotone (![0, 1] : Fin 2 → Fin 3) by
          unfold Monotone; decide).functor),
        stdSimplex.obj₀Equiv.symm 0) :
          ((ihom (nerve (Fin 2))).obj (nerve (Fin 3)) ⊗ Δ[0]) _⦋0⦌) ∈
      (coCartesianSections (nerveMap monotone_collapse.functor)
        (fst (nerve (Fin 2)) (Δ[0] : SSet.{0}))).obj (op ⦋0⦌)) ∧
    ¬ (((homVertexEquiv _ _ (nerveMap (show Monotone (![0, 2] : Fin 2 → Fin 3) by
          unfold Monotone; decide).functor),
        stdSimplex.obj₀Equiv.symm 0) :
          ((ihom (nerve (Fin 2))).obj (nerve (Fin 3)) ⊗ Δ[0]) _⦋0⦌) ∈
      (coCartesianSections (nerveMap monotone_collapse.functor)
        (fst (nerve (Fin 2)) (Δ[0] : SSet.{0}))).obj (op ⦋0⦌)) := by
  refine ⟨?_, fun hmem => ?_⟩
  · rw [vertex_mem_coCartesianSections_iff, lift_fst]
    exact (isCoCartesianSection_collapse_iff _ (by decide)).2 rfl
  · rw [vertex_mem_coCartesianSections_iff, lift_fst] at hmem
    exact absurd ((isCoCartesianSection_collapse_iff _ (by decide)).1 hmem) (by decide)

/-! ### Evaluation and restriction -/

/-- The value at `k` of a map to the coCartesian sections is the value at `k` of its family, in
every dimension. -/
theorem comp_eval (q : X ⟶ B) (g : K ⊗ T ⟶ B) (k : K _⦋0⦌)
    (h : L ⟶ (coCartesianSections q g : SSet.{u})) :
    h ≫ coCartesianSectionsEval q g k = lift (SSet.const k) (𝟙 L) ≫
      MonoidalClosed.uncurry (h ≫ (coCartesianSections q g).ι ≫ fst _ _) := by
  rw [MonoidalClosed.uncurry_natural_left, coCartesianSectionsEval]
  exact comp_lift_const_assoc k h _

/-- Over a constant one-point family every vertex of the fibre is the value of a section. -/
theorem exists_eval_point_eq (q : X ⟶ B) (hq : ∀ v : X _⦋0⦌, IsCoCartesianEdge q (X.σ 0 v))
    (g : Δ[0] ⊗ T ⟶ B) (k : (Δ[0] : SSet.{u}) _⦋0⦌) (t : T _⦋0⦌) (v : X _⦋0⦌)
    (hv : q.app _ v = g.app _ (k, t)) :
    ∃ x : (coCartesianSections q g : SSet.{u}) _⦋0⦌,
      (coCartesianSectionsProj q g).app _ x = t ∧ (coCartesianSectionsEval q g k).app _ x = v := by
  have hs : (SSet.const v : Δ[0] ⟶ X) ≫ q = lift (𝟙 _) (SSet.const t) ≫ g := by
    rw [SSet.const_comp, hv]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    refine congrArg (g.app _) (Prod.ext ?_ ?_)
    · exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    · exact (SSet.yonedaEquiv_const t).symm
  refine ⟨⟨_, (vertex_mem_coCartesianSections_iff q g (SSet.const v) t).2
    ⟨hs, fun e => by rw [const_app_one]; exact hq v⟩⟩, rfl, ?_⟩
  refine (coCartesianSectionsEval_vertex q g k _).trans ?_
  change ((homVertexEquiv _ X).symm (homVertexEquiv _ X (SSet.const v))).app _ k = v
  rw [Equiv.symm_apply_apply]
  simp

/-- For a map of `X` to itself every vertex of the fibre is the value of a section at the point:
evaluation gives the section, not its image in the base. -/
theorem exists_eval_selfMap_eq (q : X ⟶ X) (hq : ∀ v : X _⦋0⦌, IsCoCartesianEdge q (X.σ 0 v))
    (g : Δ[0] ⊗ T ⟶ X) (k : (Δ[0] : SSet.{u}) _⦋0⦌) (t : T _⦋0⦌) (v : X _⦋0⦌)
    (hv : q.app _ v = g.app _ (k, t)) :
    ∃ x : (coCartesianSections q g : SSet.{u}) _⦋0⦌,
      (coCartesianSectionsEval q g k).app _ x = v :=
  (exists_eval_point_eq q hq g k t v hv).imp fun _ h => h.2

/-- Evaluation at an initial object, as at a cone point, is a trivial fibration onto the pullback
of `q` along the value of `g` there. -/
theorem exists_eval_trivialFibration {P D : Type u} [Category.{0} P] [Category.{0} D]
    {q : X ⟶ nerve D} (hq : IsCoCartesianFibration q) (g : nerve P ⊗ T ⟶ nerve D) {x₀ : P}
    (h₀ : Limits.IsInitial x₀) {Y : SSet.{u}} {t : Y ⟶ X} {π : Y ⟶ T}
    (sq : IsPullback t π q (lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 T) ≫ g)) :
    ∃ e : (coCartesianSections q g : SSet.{u}) ⟶ Y,
      e ≫ π = coCartesianSectionsProj q g ∧
      e ≫ t = coCartesianSectionsEval q g (nerveEquiv.symm x₀) ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp e :=
  hq.exists_evaluation_trivialFibration h₀ sq

/-- The family of a restriction is the family restricted along `a`, in every dimension. -/
theorem uncurry_restrict (q : X ⟶ B) (g : K ⊗ T ⟶ B) (a : K' ⟶ K) :
    MonoidalClosed.uncurry (coCartesianSectionsRestrict q g a ≫
        (coCartesianSections q (a ▷ T ≫ g)).ι ≫ fst _ _) =
      a ▷ _ ≫ MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _) := by
  rw [coCartesianSectionsRestrict, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst,
    ← Category.assoc, MonoidalClosed.uncurry_pre_app]

/-- Evaluating a restriction at `k` is evaluating at the image of `k`. -/
theorem restrict_eval (q : X ⟶ B) (g : K ⊗ T ⟶ B) (a : K' ⟶ K) (k : K' _⦋0⦌) :
    coCartesianSectionsRestrict q g a ≫ coCartesianSectionsEval q (a ▷ T ≫ g) k =
      coCartesianSectionsEval q g (a.app _ k) := by
  rw [comp_eval, uncurry_restrict, ← Category.assoc, coCartesianSectionsEval]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, lift_fst]
  · simp

/-- Restriction of the coCartesian sections of the identity is an isomorphism along every map,
both sides being the parameter: restriction keeps the parameter. -/
theorem isIso_restrict_id (g : K ⊗ T ⟶ B) (a : K' ⟶ K) :
    IsIso (coCartesianSectionsRestrict (𝟙 B) g a) := by
  have := isIso_proj_id (a ▷ T ≫ g)
  have : IsIso (coCartesianSectionsRestrict (𝟙 B) g a ≫
      coCartesianSectionsProj (𝟙 B) (a ▷ T ≫ g)) := by
    rw [coCartesianSectionsRestrict_proj]
    exact isIso_proj_id g
  exact IsIso.of_isIso_comp_right (coCartesianSectionsRestrict (𝟙 B) g a)
    (coCartesianSectionsProj (𝟙 B) (a ▷ T ≫ g))

/-- Over a base that is constant along `K`, as for the sections of the pullback of one fibre,
restricting along a map of `K` to itself moves the values along that map. -/
theorem restrict_eval_selfMap_constantBase (q : X ⟶ B) (c : T ⟶ B) (a : K ⟶ K) (k : K _⦋0⦌) :
    coCartesianSectionsRestrict q (snd K T ≫ c) a ≫
        coCartesianSectionsEval q (a ▷ T ≫ snd K T ≫ c) k =
      coCartesianSectionsEval q (snd K T ≫ c) (a.app _ k) :=
  restrict_eval q (snd K T ≫ c) a k

/-- Restriction along a map of `K` to itself acts on the sections and not on the parameter, also when
the vertices of `K` are the parameters. -/
theorem restrict_proj_selfMap {X K : SSet.{u}} (q : X ⟶ 𝟙_ SSet.{u}) (a : K ⟶ K) :
    coCartesianSectionsRestrict q (toUnit (K ⊗ K)) a ≫
        coCartesianSectionsProj q (a ▷ K ≫ toUnit (K ⊗ K)) =
      coCartesianSectionsProj q (toUnit (K ⊗ K)) :=
  coCartesianSectionsRestrict_proj q _ a

/-- Restriction along the identity changes nothing, and restriction along a composite is the
composite of the restrictions. -/
theorem restrict_id_and_comp (q : X ⟶ B) (g : K ⊗ T ⟶ B) (a : K' ⟶ K) (b : L ⟶ K') :
    coCartesianSectionsRestrict q g (𝟙 K) ≫ (coCartesianSections q (𝟙 K ▷ T ≫ g)).ι =
        (coCartesianSections q g).ι ∧
      coCartesianSectionsRestrict q g a ≫ coCartesianSectionsRestrict q (a ▷ T ≫ g) b ≫
          (coCartesianSections q (b ▷ T ≫ a ▷ T ≫ g)).ι =
        coCartesianSectionsRestrict q g (b ≫ a) ≫
          (coCartesianSections q ((b ≫ a) ▷ T ≫ g)).ι := by
  simp only [coCartesianSectionsRestrict, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
    Category.assoc, MonoidalClosed.pre_id, MonoidalClosed.pre_map, NatTrans.id_app,
    NatTrans.comp_app, id_whiskerRight, comp_whiskerRight, Category.comp_id, and_self]

end InfinityCat.CoCartesianSectionsSanity
