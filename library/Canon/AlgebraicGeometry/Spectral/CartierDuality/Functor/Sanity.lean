import Canon.AlgebraicGeometry.Spectral.CartierDuality.Functor

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial

noncomputable section

set_option hygiene false in
local notation "N(Fin∗)" => nerve (AsSmall.{u} FinBasedSet.Skel)

namespace SSet

/-- Homotopy over a base is reflexive. -/
theorem homotopicOver_refl {S T B : SSet.{u}} (π : T ⟶ B) (f : S ⟶ T) : HomotopicOver π f f :=
  ⟨RelativeMorphism.Homotopy.refl _, Category.assoc _ _ _⟩

/-- A simplicial set mapping to an empty `⊥` has no simplices. -/
theorem false_of_to_bot {K S : SSet.{u}} (e : S ⟶ ((⊥ : K.Subcomplex) : SSet.{u}))
    {n : SimplexCategoryᵒᵖ} (x : S.obj n) : False :=
  absurd (e.app n x).2 (by
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false, not_false_eq_true])

/-- Maps out of a simplicial set mapping to an empty `⊥` agree. -/
theorem eq_of_to_bot {K S R : SSet.{u}} (e : S ⟶ ((⊥ : K.Subcomplex) : SSet.{u}))
    (f g : S ⟶ R) : f = g := by
  ext n x
  exact (false_of_to_bot e x).elim

/-- Maps out of a simplicial set mapping to an empty `⊥` are homotopic over anything. -/
theorem homotopicOver_of_to_bot {K S T B : SSet.{u}} (e : S ⟶ ((⊥ : K.Subcomplex) : SSet.{u}))
    (π : T ⟶ B) (f g : S ⟶ T) : HomotopicOver π f g := by
  rw [eq_of_to_bot e f g]
  exact homotopicOver_refl π g

/-- The nerve of the empty category maps to every simplicial set. -/
def fromEmptyNerve (Y : SSet.{u}) : nerve (AsSmall.{u} (Discrete (Fin 0))) ⟶ Y where
  app _ := ↾fun x => (AsSmall.down.obj (x.obj 0)).as.elim0
  naturality _ _ _ := by ext x; exact (AsSmall.down.obj (x.obj 0)).as.elim0

/-- Maps out of `N(∅) × Z` agree. -/
theorem emptyNerve_hom_ext {Y Z : SSet.{u}}
    (f g : nerve (AsSmall.{u} (Discrete (Fin 0))) ⊗ Z ⟶ Y) : f = g := by
  ext n x
  exact (AsSmall.down.obj (x.1.obj 0)).as.elim0

/-- The two vertices of `Δ¹` are distinct points. -/
theorem const_zero_ne_one : (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≠
    const (stdSimplex.obj₀Equiv.symm 1) := by
  intro h
  have h' := congrArg yonedaEquiv h
  rw [yonedaEquiv_const, yonedaEquiv_const] at h'
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h') (by decide)

/-- `⟨2⟩ ∧ ⟨3⟩ = ⟨6⟩` in `N(Fin∗)`. Catches a wedge (`⟨5⟩`), a dropped or repeated factor.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
theorem finPointedSmash_two_three :
    finPointedSmash.{u}.app _
      ((finPointedVertex 2, finPointedVertex 3) : (N(Fin∗) ⊗ N(Fin∗)) _⦋0⦌) = finPointedVertex 6 :=
  ComposableArrows.ext₀ rfl

/-- Degenerate: `⟨0⟩ ∧ ⟨5⟩ = ⟨0⟩` (the basepoint absorbs). Catches a wedge or a product of the
underlying sets. Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
theorem finPointedSmash_zero :
    finPointedSmash.{u}.app _
      ((finPointedVertex 0, finPointedVertex 5) : (N(Fin∗) ⊗ N(Fin∗)) _⦋0⦌) = finPointedVertex 0 :=
  ComposableArrows.ext₀ rfl

variable {Q T T' T'' : SSet.{u}}

/-- Degenerate: an isomorphism onto `Q × N(Fin∗)`, e.g. the zero functor `∗ = 𝟙`, is
`CMon`-valued. Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
theorem isCMonValued_of_isIso (X : T ⟶ Q ⊗ N(Fin∗)) [IsIso X] : IsCMonValued X := by
  refine ⟨MorphismProperty.rlp_of_isIso _ _, fun n => ?_⟩
  have h1 : IsIso (sectionSpaceProj X (segalConeNerve n)) := by
    unfold sectionSpaceProj; infer_instance
  have h2 : IsIso (sectionSpaceProj X (segalLegs n ≫ segalConeNerve n)) := by
    unfold sectionSpaceProj; infer_instance
  have hf : sectionRestrict X (segalLegs n) (segalConeNerve n) ≫
      sectionSpaceProj X (segalLegs n ≫ segalConeNerve n) =
        sectionSpaceProj X (segalConeNerve n) := pullback.lift_snd _ _ _
  refine ⟨hf, sectionSpaceProj X _ ≫ inv (sectionSpaceProj X (segalConeNerve n)),
    by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id], ?_, ?_⟩
  · rw [reassoc_of% hf, IsIso.hom_inv_id]
    exact ⟨RelativeMorphism.Homotopy.refl _, Category.assoc _ _ _⟩
  · rw [show (sectionSpaceProj X _ ≫ inv (sectionSpaceProj X (segalConeNerve n))) ≫
        sectionRestrict X (segalLegs n) (segalConeNerve n) = 𝟙 _ by
      rw [← cancel_mono (sectionSpaceProj X (segalLegs n ≫ segalConeNerve n)),
        Category.assoc, hf, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        Category.id_comp]]
    exact ⟨RelativeMorphism.Homotopy.refl _, Category.assoc _ _ _⟩

/-- Characterisation (`X(q)⟨0⟩ ≃ ∗`): a `CMon`-valued functor on a base with a vertex has a point,
from the Segal condition at `n = 0` (sections over the cone point `⟨0⟩` against the empty family
of legs). Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
theorem IsCMonValued.nonempty {X : T ⟶ Q ⊗ N(Fin∗)} (hX : IsCMonValued X) (q : Q _⦋0⦌) :
    Nonempty (Δ[0] ⟶ T) := by
  obtain ⟨-, g, -, -⟩ := hX.2 0
  let a : Δ[0] ⟶ (ihom (nerve (AsSmall.{u} (Discrete (Fin 0))))).obj T :=
    curry (fst _ _ ≫ fromEmptyNerve T)
  have ha : a ≫ (ihom _).map X = const q ≫ curry (lift (snd _ Q)
      (fst _ Q ≫ segalLegs 0 ≫ segalConeNerve.{u} 0)) :=
    uncurry_injective (emptyNerve_hom_ext _ _)
  exact ⟨lift (const (nerveEquiv.symm (AsSmall.up.obj WithInitial.star))) (𝟙 _) ≫
    uncurry (pullback.lift a (const q) ha ≫ g ≫ pullback.fst _ _)⟩

/-- Non-instance: over a base with a vertex, the empty functor `∅` is not `CMon-valued` (its
fibre over `⟨0⟩` is empty; catches a predicate without the Segal condition).
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
theorem not_isCMonValued_bot (q : Q _⦋0⦌) :
    ¬ IsCMonValued (⊥ : (Q ⊗ N(Fin∗)).Subcomplex).ι := fun h =>
  (h.nonempty q).elim fun e => false_of_to_bot e (stdSimplex.obj₀Equiv.symm 0)

/-- A pairing sends `X(A)⟨2⟩ × Y(A)⟨3⟩` to `Z(A)⟨6⟩`: catches a pairing over the wrong arity or
over unmatched algebras. Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
theorem CMonPairing.arity_two_three {X : T ⟶ Q ⊗ N(Fin∗)} {Y : T' ⟶ Q ⊗ N(Fin∗)}
    {Z : T'' ⟶ Q ⊗ N(Fin∗)} (μ : CMonPairing X Y Z) (x : Δ[0] ⟶ T) (y : Δ[0] ⟶ T')
    (h : x ≫ X ≫ fst _ _ = y ≫ Y ≫ fst _ _) (hx : x ≫ X ≫ snd _ _ = const (finPointedVertex 2))
    (hy : y ≫ Y ≫ snd _ _ = const (finPointedVertex 3)) :
    yonedaEquiv (pullback.lift x y h ≫ μ.map ≫ Z ≫ snd _ _) = finPointedVertex 6 := by
  rw [reassoc_of% μ.map_proj, pairingBase, lift_snd, ← Category.assoc, comp_lift,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc, hx, hy, yonedaEquiv_comp]
  exact ComposableArrows.ext₀ rfl

/-- Homotopic over `π` implies equal after `π`: catches a homotopy not required to lie over the
base. Catalogue: ht-con-cartier-duality-4. -/
theorem HomotopicOver.comp_eq {B S : SSet.{u}} {π : T ⟶ B} {f g : S ⟶ T}
    (h : HomotopicOver π f g) : f ≫ π = g ≫ π := by
  obtain ⟨H, hH⟩ := h
  have h1 := ι₁ ≫= hH
  rw [Homotopy.h₁_assoc, ι₁_fst_assoc] at h1
  exact h1.symm

/-- Non-instance: the two vertices of `Δ¹` are homotopic, but not over `𝟙 Δ¹`.
Catalogue: ht-con-cartier-duality-4. -/
theorem not_homotopicOver_id_zero_one :
    ¬ HomotopicOver (𝟙 (Δ[1] : SSet.{u}))
      (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (const (stdSimplex.obj₀Equiv.symm 1)) := by
  intro h
  have h' := h.comp_eq
  rw [Category.comp_id, Category.comp_id] at h'
  exact const_zero_ne_one h'

/-- Degenerate inhabitant: the pairing `∗ ^ ∗ → ∗` of terminal functors over a point. Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
theorem pairing_point_nonempty :
    Nonempty (CMonPairing (𝟙 ((Δ[0] : SSet.{u}) ⊗ N(Fin∗))) (𝟙 ((Δ[0] : SSet.{u}) ⊗ N(Fin∗)))
      (𝟙 ((Δ[0] : SSet.{u}) ⊗ N(Fin∗)))) :=
  ⟨⟨pairingBase _ _, Category.comp_id _⟩⟩

/-- `X ^ Y` has a point over a nonempty base, since it is `CMon`-valued: the bare external product
`∅ ×_Q T'`, which is empty, is not `∅ ^ Y`. Catalogue:
ht-not-smash-product-notation-x-y-for-e-spaces. -/
theorem CMonSmashProduct.total_nonempty {X : T ⟶ Q ⊗ N(Fin∗)} {Y : T' ⟶ Q ⊗ N(Fin∗)}
    (P : CMonSmashProduct X Y) (q : Q _⦋0⦌) : Nonempty (Δ[0] ⟶ P.total) :=
  P.proj_isCMonValued.nonempty q

/-- Rigidity of `X ^ Y`: an endomorphism over the base fixing the universal pairing up to homotopy
is homotopic to the identity (fails for a total space with a non-trivial automorphism over the
pairing; catches a smash product without uniqueness). Catalogue:
ht-not-smash-product-notation-x-y-for-e-spaces. -/
theorem CMonSmashProduct.rigid {X : T ⟶ Q ⊗ N(Fin∗)} {Y : T' ⟶ Q ⊗ N(Fin∗)}
    (P : CMonSmashProduct X Y) (e : P.total ⟶ P.total) (he : e ≫ P.proj = P.proj)
    (hH : HomotopicOver P.proj (P.pairing.map ≫ e) P.pairing.map) :
    HomotopicOver P.proj e (𝟙 _) :=
  P.unique P.proj P.proj_isCMonValued e (𝟙 _) he (Category.id_comp _)
    (by rwa [Category.comp_id])

/-- Functoriality `X ^ id = id`: catches `X ^ f` not acting by `f` on the second factor.
Catalogue: ht-def-a-pairing-exhibiting-one-functor-as-the-cartier-dual-of-anot. -/
theorem pairingMapRight_id (X : T ⟶ Q ⊗ N(Fin∗)) (Y : T' ⟶ Q ⊗ N(Fin∗)) :
    pairingMapRight X (𝟙 T') (Category.id_comp Y) = 𝟙 _ := by
  apply pullback.hom_ext <;>
    simp only [pairingMapRight, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
      Category.id_comp]

/-- The terminal functor is a right dual of `∅` (for any target `Z`). -/
theorem exhibitsRightDual_bot {Z : T'' ⟶ Q ⊗ N(Fin∗)}
    (μ : CMonPairing (⊥ : (Q ⊗ N(Fin∗)).Subcomplex).ι (𝟙 (Q ⊗ N(Fin∗))) Z) :
    μ.ExhibitsRightDual := by
  intro S W _
  refine ⟨fun ν => ⟨W, Category.comp_id _, homotopicOver_of_to_bot (pullback.fst _ _) _ _ _⟩,
    fun f g hf hg _ => ?_⟩
  rw [show f = g by simpa only [Category.comp_id] using hf.trans hg.symm]
  exact homotopicOver_refl _ _

/-- Non-instance: over a base with a vertex, `∅` is not a right dual of `∅` (catches a duality
without the existence clause). Catalogue:
ht-def-a-pairing-exhibiting-one-functor-as-the-cartier-dual-of-anot. -/
theorem not_exhibitsRightDual_bot_bot (q : Q _⦋0⦌) {Z : T'' ⟶ Q ⊗ N(Fin∗)}
    (μ : CMonPairing (⊥ : (Q ⊗ N(Fin∗)).Subcomplex).ι (⊥ : (Q ⊗ N(Fin∗)).Subcomplex).ι Z) :
    ¬ μ.ExhibitsRightDual := by
  intro h
  obtain ⟨f, -, -⟩ := (h (𝟙 (Q ⊗ N(Fin∗))) (isCMonValued_of_isIso _)).1
    ⟨pullback.fst _ _ ≫ Subcomplex.isInitialBot.to _, eq_of_to_bot (pullback.fst _ _) _ _⟩
  exact false_of_to_bot f ((q, finPointedVertex 1) : (Q ⊗ N(Fin∗)) _⦋0⦌)

/-- Non-instance: over a base with a vertex, `∅` is not a left dual of `∅` (catches a duality
without the existence clause). Catalogue:
ht-def-a-pairing-exhibiting-one-functor-as-the-cartier-dual-of-anot. -/
theorem not_exhibitsLeftDual_bot_bot (q : Q _⦋0⦌) {Z : T'' ⟶ Q ⊗ N(Fin∗)}
    (μ : CMonPairing (⊥ : (Q ⊗ N(Fin∗)).Subcomplex).ι (⊥ : (Q ⊗ N(Fin∗)).Subcomplex).ι Z) :
    ¬ μ.ExhibitsLeftDual := by
  intro h
  obtain ⟨f, -, -⟩ := (h (𝟙 (Q ⊗ N(Fin∗))) (isCMonValued_of_isIso _)).1
    ⟨pullback.snd _ _ ≫ Subcomplex.isInitialBot.to _, eq_of_to_bot (pullback.snd _ _) _ _⟩
  exact false_of_to_bot f ((q, finPointedVertex 1) : (Q ⊗ N(Fin∗)) _⦋0⦌)

/-- Maps from a `CMon`-valued `W` into a right dual of `∅` are unique up to homotopy (`D(∅)` is
terminal): catches a duality without the uniqueness clause. Catalogue:
ht-def-a-pairing-exhibiting-one-functor-as-the-cartier-dual-of-anot. -/
theorem ExhibitsRightDual.bot_homotopicOver {Y : T' ⟶ Q ⊗ N(Fin∗)} {Z : T'' ⟶ Q ⊗ N(Fin∗)}
    {μ : CMonPairing (⊥ : (Q ⊗ N(Fin∗)).Subcomplex).ι Y Z} (hμ : μ.ExhibitsRightDual) {S : SSet.{u}}
    (W : S ⟶ Q ⊗ N(Fin∗)) (hW : IsCMonValued W) (f g : S ⟶ T') (hf : f ≫ Y = W)
    (hg : g ≫ Y = W) : HomotopicOver Y f g :=
  (hμ W hW).2 f g hf hg (homotopicOver_of_to_bot (pullback.fst _ _) _ _ _)

/-- Maps from a `CMon`-valued `W` into a left dual of `∅` are unique up to homotopy: catches a
left duality without the uniqueness clause. Catalogue:
ht-def-a-pairing-exhibiting-one-functor-as-the-cartier-dual-of-anot. -/
theorem ExhibitsLeftDual.bot_homotopicOver {X : T ⟶ Q ⊗ N(Fin∗)} {Z : T'' ⟶ Q ⊗ N(Fin∗)}
    {μ : CMonPairing X (⊥ : (Q ⊗ N(Fin∗)).Subcomplex).ι Z} (hμ : μ.ExhibitsLeftDual) {S : SSet.{u}}
    (W : S ⟶ Q ⊗ N(Fin∗)) (hW : IsCMonValued W) (f g : S ⟶ T) (hf : f ≫ X = W)
    (hg : g ≫ X = W) : HomotopicOver X f g :=
  (hμ W hW).2 f g hf hg (homotopicOver_of_to_bot (pullback.snd _ _) _ _ _)

/-- Functoriality `id ^ Y = id`: catches `f ^ Y` not acting by `f` on the first factor.
Catalogue: ht-def-a-pairing-exhibiting-one-functor-as-the-cartier-dual-of-anot. -/
theorem pairingMapLeft_id (X : T ⟶ Q ⊗ N(Fin∗)) (Y : T' ⟶ Q ⊗ N(Fin∗)) :
    pairingMapLeft Y (𝟙 T) (Category.id_comp X) = 𝟙 _ := by
  apply pullback.hom_ext <;>
    simp only [pairingMapLeft, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
      Category.id_comp]

/-- `μ ∘ (X ^ id) = μ`: catches a `precompRight` that does not precompose with `X ^ f`.
Catalogue: ht-def-a-pairing-exhibiting-one-functor-as-the-cartier-dual-of-anot. -/
theorem CMonPairing.precompRight_id {X : T ⟶ Q ⊗ N(Fin∗)} {Y : T' ⟶ Q ⊗ N(Fin∗)}
    {Z : T'' ⟶ Q ⊗ N(Fin∗)} (μ : CMonPairing X Y Z) :
    μ.precompRight (𝟙 T') (Category.id_comp Y) = μ := by
  cases μ
  simp only [CMonPairing.precompRight, pairingMapRight_id, Category.id_comp]

/-- Evaluating the transpose of `g : K × Y ⟶ X` at a vertex `k` of `K`. -/
theorem cartierSanity_curry_comp_evalAt {K X Y : SSet.{u}} (g : K ⊗ Y ⟶ X) (k : K _⦋0⦌) :
    curry g ≫ evalAt X k = lift (const k) (𝟙 Y) ≫ g := by
  rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    show lift (const k) (curry g) = lift (const k) (𝟙 Y) ≫ (K ◁ curry g) by
      rw [lift_whiskerLeft, Category.id_comp],
    Category.assoc, whiskerLeft_curry_ihom_ev_app]

/-- The edge `0 → 1` of the walking arrow, a point of `Δ¹_{0/}`. -/
def arrowPoint : Δ[0] ⟶ underSpace (Δ[1] : SSet.{0}) (stdSimplex.obj₀Equiv.symm 0) :=
  pullback.lift (curry (fst Δ[1] Δ[0])) (𝟙 _)
    (by rw [cartierSanity_curry_comp_evalAt, lift_fst, Category.id_comp])

/-- The edge `0 → 1` has target `1`. -/
theorem arrowPoint_corepresented :
    arrowPoint ≫ corepresented _ _ = const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [arrowPoint, corepresented, pullback.lift_fst_assoc, cartierSanity_curry_comp_evalAt,
    lift_fst]

/-- Test (variance): on the walking arrow, `X_0` at the object `0 → 1` of `Δ¹_{0/}` is `X(1)`.
Catalogue: ht-con-base-change-of-a-cmon-valued-functor-along-a-commutative-alg. -/
theorem baseChangeCMon_arrow {T : SSet.{0}}
    (X : T ⟶ (Δ[1] : SSet.{0}) ⊗ nerve (AsSmall.{0} FinBasedSet.Skel)) (m : ℕ) (x : Δ[0] ⟶ T)
    (hx : x ≫ X = lift (const (stdSimplex.obj₀Equiv.symm 1)) (const (finPointedVertex m))) :
    ∃ s : Δ[0] ⟶ _, s ≫ baseChangeCMon X (stdSimplex.obj₀Equiv.symm 0) =
      lift arrowPoint (const (finPointedVertex m)) ∧ s ≫ pullback.fst _ _ = x :=
  ⟨pullback.lift x (lift arrowPoint (const (finPointedVertex m)))
    (by rw [hx, lift_whiskerRight, arrowPoint_corepresented]),
    pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩

/-- Non-instance (variance): for `X` supported at `0` of the walking arrow, `X_0` has no point
over the object `0 → 1` (catches restriction along the source of the edge, `X_A(A → B) = X(A)`).
Catalogue: ht-con-base-change-of-a-cmon-valued-functor-along-a-commutative-alg. -/
theorem baseChangeCMon_arrow_source_empty (m : ℕ) (s : Δ[0] ⟶ _)
    (hs : s ≫ baseChangeCMon ((const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ (Δ[1] : SSet.{0})) ▷
      nerve (AsSmall.{0} FinBasedSet.Skel)) (stdSimplex.obj₀Equiv.symm 0) =
        lift arrowPoint (const (finPointedVertex m))) : False := by
  have h := s ≫= pullback.condition =≫ fst _ _
  have hs' := hs =≫ fst _ _
  simp only [Category.assoc, whiskerRight_fst, comp_const, lift_fst, baseChangeCMon,
    restrictCMon] at h hs'
  rw [reassoc_of% hs', arrowPoint_corepresented] at h
  exact const_zero_ne_one h

/-- Agreement: `(G^* X)(q') = X(G q')`, on points, in every arity `⟨m⟩` (catches a `G^*` that
forgets the arity). Catalogue: ht-con-base-change-adjunction-on-cmon-valued-functor-categories. -/
theorem restrictCMon_point {Q' : SSet.{u}} (G : Q' ⟶ Q) (X : T ⟶ Q ⊗ N(Fin∗)) (q' : Q' _⦋0⦌)
    (m : ℕ) (x : Δ[0] ⟶ T)
    (hx : x ≫ X = lift (const (G.app _ q')) (const (finPointedVertex m))) :
    ∃ s : Δ[0] ⟶ _, s ≫ restrictCMon G X = lift (const q') (const (finPointedVertex m)) ∧
      s ≫ pullback.fst _ _ = x :=
  ⟨pullback.lift x _ (by rw [hx, lift_whiskerRight, const_comp]),
    pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩

/-- Functoriality `G^* id = id`: catches `G^* ψ` not acting by `ψ` on the total space.
Catalogue: ht-con-base-change-adjunction-on-cmon-valued-functor-categories. -/
theorem restrictCMonMap_id {Q' : SSet.{u}} (G : Q' ⟶ Q) (X : T ⟶ Q ⊗ N(Fin∗)) :
    restrictCMonMap G (𝟙 T) (Category.id_comp X) = 𝟙 _ := by
  apply pullback.hom_ext <;>
    simp only [restrictCMonMap, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
      Category.id_comp]

/-- Agreement: at restricted points `x ∈ (G^*X)(q')⟨2⟩`, `y ∈ (G^*Y)(q')⟨3⟩`, `G^*μ (x, y)` is
`μ (x, y)` and lies over `(q', ⟨6⟩)` (catches a `G^*μ` not computed by `μ`, or over the wrong
arity). Catalogue: ht-con-base-change-adjunction-on-cmon-valued-functor-categories. -/
theorem CMonPairing.restrict_point {Q' : SSet.{u}} (G : Q' ⟶ Q) {X : T ⟶ Q ⊗ N(Fin∗)}
    {Y : T' ⟶ Q ⊗ N(Fin∗)} {Z : T'' ⟶ Q ⊗ N(Fin∗)} (μ : CMonPairing X Y Z) (q' : Q' _⦋0⦌)
    (x : Δ[0] ⟶ pullback X (G ▷ N(Fin∗))) (y : Δ[0] ⟶ pullback Y (G ▷ N(Fin∗)))
    (hx : x ≫ restrictCMon G X = lift (const q') (const (finPointedVertex 2)))
    (hy : y ≫ restrictCMon G Y = lift (const q') (const (finPointedVertex 3))) :
    ∃ (h : x ≫ restrictCMon G X ≫ fst _ _ = y ≫ restrictCMon G Y ≫ fst _ _)
      (h' : (x ≫ pullback.fst _ _) ≫ X ≫ fst _ _ = (y ≫ pullback.fst _ _) ≫ Y ≫ fst _ _),
      pullback.lift x y h ≫ (μ.restrict G).map ≫ pullback.fst _ _ =
        pullback.lift (x ≫ pullback.fst _ _) (y ≫ pullback.fst _ _) h' ≫ μ.map ∧
      pullback.lift x y h ≫ (μ.restrict G).map ≫ restrictCMon G Z =
        lift (const q') (const (finPointedVertex 6)) := by
  have h : x ≫ restrictCMon G X ≫ fst _ _ = y ≫ restrictCMon G Y ≫ fst _ _ := by
    rw [reassoc_of% hx, reassoc_of% hy, lift_fst, lift_fst]
  have h' : (x ≫ pullback.fst _ _) ≫ X ≫ fst _ _ = (y ≫ pullback.fst _ _) ≫ Y ≫ fst _ _ := by
    have ex := x ≫= pullback.condition (f := X) (g := G ▷ N(Fin∗)) =≫ fst _ _
    have ey := y ≫= pullback.condition (f := Y) (g := G ▷ N(Fin∗)) =≫ fst _ _
    simp only [Category.assoc, whiskerRight_fst] at ex ey ⊢
    rw [ex, ey]
    simp only [restrictCMon] at h
    rw [reassoc_of% h]
  refine ⟨h, h', ?_, ?_⟩
  · rw [CMonPairing.restrict, pullback.lift_fst, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [pairingSourceRestrict, Category.assoc, pullback.lift_fst]
      erw [pullback.lift_fst]
      rw [pullback.lift_fst_assoc]
    · rw [pairingSourceRestrict, Category.assoc, pullback.lift_snd]
      erw [pullback.lift_snd]
      rw [pullback.lift_snd_assoc]
  · rw [(μ.restrict G).map_proj, pairingBase]
    apply CartesianMonoidalCategory.hom_ext
    · rw [comp_lift, lift_fst, lift_fst, pullback.lift_fst_assoc, reassoc_of% hx, lift_fst]
    · rw [comp_lift, lift_snd, lift_snd, ← Category.assoc, comp_lift,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc,
        show x ≫ restrictCMon G X ≫ snd _ _ = const (finPointedVertex 2) by
          rw [reassoc_of% hx, lift_snd],
        show y ≫ restrictCMon G Y ≫ snd _ _ = const (finPointedVertex 3) by
          rw [reassoc_of% hy, lift_snd]]
      exact (yonedaEquiv.injective (by rw [yonedaEquiv_comp]; exact ComposableArrows.ext₀ rfl))

/-- The canonical map `X ⟶ 𝟙^* X` (inverse to the first projection). -/
def restrictIdLift (X : T ⟶ Q ⊗ N(Fin∗)) : T ⟶ pullback X (𝟙 Q ▷ N(Fin∗)) :=
  pullback.lift (𝟙 T) X (by rw [id_whiskerRight, Category.comp_id, Category.id_comp])

/-- `𝟙^* X ⟶ X` undoes `restrictIdLift`. -/
@[reassoc]
theorem restrictIdLift_fst (X : T ⟶ Q ⊗ N(Fin∗)) :
    restrictIdLift X ≫ pullback.fst _ _ = 𝟙 T :=
  pullback.lift_fst _ _ _

/-- `restrictIdLift X` lies over `X`. -/
@[reassoc]
theorem restrictIdLift_snd (X : T ⟶ Q ⊗ N(Fin∗)) :
    restrictIdLift X ≫ pullback.snd _ _ = X :=
  pullback.lift_snd _ _ _

/-- Restriction along `𝟙 Q` is `μ` under the canonical identification `T ≅ 𝟙^* T` (catches a
`G^*` on pairings that moves the pairing). Catalogue:
ht-con-base-change-adjunction-on-cmon-valued-functor-categories. -/
theorem CMonPairing.restrict_id {X : T ⟶ Q ⊗ N(Fin∗)} {Y : T' ⟶ Q ⊗ N(Fin∗)}
    {Z : T'' ⟶ Q ⊗ N(Fin∗)} (μ : CMonPairing X Y Z) :
    pullback.lift (pullback.fst _ _ ≫ restrictIdLift X) (pullback.snd _ _ ≫ restrictIdLift Y)
        (by simp only [restrictCMon, Category.assoc, restrictIdLift_snd_assoc,
          pullback.condition]) ≫ (μ.restrict (𝟙 Q)).map = μ.map ≫ restrictIdLift Z := by
  apply pullback.hom_ext
  · rw [Category.assoc, CMonPairing.restrict, pullback.lift_fst]
    simp only [Category.assoc, restrictIdLift_fst, Category.comp_id]
    rw [← Category.assoc]
    convert Category.id_comp μ.map using 2
    apply pullback.hom_ext <;>
      simp only [pairingSourceRestrict, pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, restrictIdLift_fst,
        Category.comp_id, Category.id_comp]
  · rw [Category.assoc, CMonPairing.restrict, pullback.lift_snd]
    simp only [Category.assoc, restrictIdLift_snd, μ.map_proj]
    have e1 := pullback.lift_fst (f := restrictCMon (𝟙 Q) X ≫ fst _ _)
      (g := restrictCMon (𝟙 Q) Y ≫ fst _ _) (pullback.fst (X ≫ fst _ _) (Y ≫ fst _ _) ≫
        restrictIdLift X) (pullback.snd (X ≫ fst _ _) (Y ≫ fst _ _) ≫ restrictIdLift Y)
        (by simp only [restrictCMon, Category.assoc, restrictIdLift_snd_assoc, pullback.condition])
    have e2 := pullback.lift_snd (f := restrictCMon (𝟙 Q) X ≫ fst _ _)
      (g := restrictCMon (𝟙 Q) Y ≫ fst _ _) (pullback.fst (X ≫ fst _ _) (Y ≫ fst _ _) ≫
        restrictIdLift X) (pullback.snd (X ≫ fst _ _) (Y ≫ fst _ _) ≫ restrictIdLift Y)
        (by simp only [restrictCMon, Category.assoc, restrictIdLift_snd_assoc, pullback.condition])
    simp only [pairingBase, comp_lift, comp_lift_assoc, reassoc_of% e1,
      reassoc_of% e2]
    simp only [restrictCMon, restrictIdLift_snd_assoc]

/-- `G_! Y` has a point over every vertex of a nonempty base, since it is `CMon`-valued: for
`G : ∅ ⟶ Δ⁰` the bare composite (empty) is not `G_!` of the zero functor on `∅`, which is the
zero functor `∗` (the source's `G_!(0) = 0`). Catalogue:
ht-con-base-change-adjunction-on-cmon-valued-functor-categories. -/
theorem CMonLeftKanExtension.total_nonempty {Q' : SSet.{u}} {G : Q' ⟶ Q}
    {Y : T ⟶ Q' ⊗ N(Fin∗)} (L : CMonLeftKanExtension G Y) (q : Q _⦋0⦌) :
    Nonempty (Δ[0] ⟶ L.total) :=
  L.proj_isCMonValued.nonempty q

/-- Maps out of `G_! Y` agreeing after the unit are homotopic over the base: catches a `G_!`
without uniqueness. Catalogue: ht-con-base-change-adjunction-on-cmon-valued-functor-categories. -/
theorem CMonLeftKanExtension.homotopicOver_of_eq {Q' : SSet.{u}} {G : Q' ⟶ Q}
    {Y : T ⟶ Q' ⊗ N(Fin∗)} (L : CMonLeftKanExtension G Y) {S : SSet.{u}}
    (X : S ⟶ Q ⊗ N(Fin∗)) (hX : IsCMonValued X)
    (ψ ψ' : L.total ⟶ S) (hψ : ψ ≫ X = L.proj) (hψ' : ψ' ≫ X = L.proj)
    (h : L.unit ≫ restrictCMonMap G ψ hψ = L.unit ≫ restrictCMonMap G ψ' hψ') :
    HomotopicOver X ψ ψ' :=
  L.unique X hX ψ ψ' hψ hψ' (by rw [h]; exact homotopicOver_refl _ _)

variable {E : SSet.{u}} (r : E ⟶ N(Fin∗) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)
  (u : {a : (commAlgebras r) _⦋0⦌ // IsHomInitial _ a})

/-- `D(X)` has a point, since it is `CMon`-valued: the empty functor, with the empty pairing into
`A¹`, is a Cartier dual of nothing. Catalogue: ht-con-cartier-duality-4. -/
theorem CartierDual.total_nonempty {X : T ⟶ commAlgebras r ⊗ N(Fin∗)} (D : CartierDual r u X) :
    Nonempty (Δ[0] ⟶ D.total) :=
  D.proj_isCMonValued.nonempty u.1

/-- `D(∅)` is the terminal functor. -/
theorem cartierDual_bot :
    ∃ D : CartierDual r u (⊥ : (commAlgebras r ⊗ N(Fin∗)).Subcomplex).ι,
      D.total = commAlgebras r ⊗ N(Fin∗) :=
  ⟨⟨_, 𝟙 _, isCMonValued_of_isIso _, ⟨pullback.fst _ _ ≫ Subcomplex.isInitialBot.to _,
    eq_of_to_bot (pullback.fst _ _) _ _⟩, exhibitsRightDual_bot _⟩, rfl⟩

/-- Any Cartier dual of `∅` has a point over `(1, ⟨1⟩)`, so `∅` is not one (catches a Cartier
dual without universality). Catalogue: ht-con-cartier-duality-4. -/
theorem CartierDual.bot_point
    (D : CartierDual r u (⊥ : (commAlgebras r ⊗ N(Fin∗)).Subcomplex).ι) :
    ∃ s : Δ[0] ⟶ D.total, s ≫ D.proj = lift (const u.1) (const (finPointedVertex 1)) := by
  obtain ⟨f, hf, -⟩ := (D.isDual (𝟙 _) (isCMonValued_of_isIso _)).1
    ⟨pullback.fst _ _ ≫ Subcomplex.isInitialBot.to _, eq_of_to_bot (pullback.fst _ _) _ _⟩
  exact ⟨_ ≫ f, by rw [Category.assoc, hf, Category.comp_id]⟩

namespace CartierDualitySanity

/-- Every edge is coCartesian for an isomorphism. -/
theorem isCocartesianEdge_of_isIso {X Y : SSet.{u}} (q : X ⟶ Y) [IsIso q] (e : X _⦋1⦌) :
    IsCocartesianEdge q e := fun _ _ τ _ sq =>
  ⟨⟨{ l := τ ≫ inv q
      fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
      fac_right := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }⟩⟩

/-- `CAlg(∗)^∨ ⟶ N(Fin∗)ᵒᵖ` is an isomorphism for the terminal presentation. -/
instance isIso_commAlgebraFamilyProj_id :
    IsIso (commAlgebraFamilyProj (𝟙 (N(Fin∗) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ))) := by
  have : IsIso (commAlgebraFamily (𝟙 (N(Fin∗) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ))).ι :=
    (Subfunctor.eq_top_iff_isIso _).1 (le_antisymm le_top fun _ _ _ _ _ _ =>
      isCocartesianEdge_of_isIso (𝟙 _) _)
  unfold commAlgebraFamilyProj
  infer_instance

/-- A pullback of terminal simplicial sets over a base on which they agree is terminal. -/
def isTerminalPullback {P R B : SSet.{u}} (f : P ⟶ B) (g : R ⟶ B) (hP : IsTerminal P)
    (hR : IsTerminal R) (h : ∀ {W : SSet.{u}} (a : W ⟶ P) (b : W ⟶ R), a ≫ f = b ≫ g) :
    IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun W => pullback.lift (hP.from W) (hR.from W) (h _ _))
    (fun _ _ => pullback.hom_ext (hP.hom_ext _ _) (hR.hom_ext _ _))

/-- `CAlg(∗)` is terminal. -/
def isTerminalCommAlgebras :
    IsTerminal (commAlgebras (𝟙 (N(Fin∗) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ))) :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd _ _)).symm

/-- Mapping spaces of a terminal simplicial set are terminal. -/
def isTerminalHomSpace {X : SSet.{u}} (hX : IsTerminal X) (a b : X _⦋0⦌) :
    IsTerminal (homSpace X a b) :=
  isTerminalPullback _ _ (hX.isTerminalObj (ihom _) X) stdSimplex.isTerminalObj₀
    fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hX.hom_ext _ _)

/-- Every vertex of a terminal simplicial set is initial. -/
theorem isHomInitial_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomInitial X v := fun w =>
  have := isIso_of_isTerminal (isTerminalHomSpace hX v w) isTerminalTensorUnit (toUnit _)
  MorphismProperty.rlp_of_isIso _ _

/-- The unit algebra of `∗`: the vertex of `CAlg(∗)`, which is initial. -/
def terminalUnit : {a : (commAlgebras (𝟙 (N(Fin∗) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)))
    _⦋0⦌ // IsHomInitial _ a} :=
  ⟨yonedaEquiv (isTerminalCommAlgebras.from Δ[0]),
    isHomInitial_of_isTerminal isTerminalCommAlgebras _⟩

/-- Degenerate witness of `CartierDual`: over `C = ∗`, the dual `D(∅) = ∗` of the empty functor. -/
def terminalCartierDualBot : CartierDual (𝟙 (N(Fin∗) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ))
    terminalUnit (⊥ : (commAlgebras (𝟙 (N(Fin∗) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)) ⊗
      N(Fin∗)).Subcomplex).ι :=
  (cartierDual_bot _ _).choose

/-- The empty base `N(∅)`. -/
abbrev emptyBase : SSet.{u} := nerve (AsSmall.{u} (Discrete (Fin 0)))

/-- Maps out of a simplicial set mapping to `N(∅) × N(Fin∗)` agree. -/
theorem hom_ext_of_to_emptyBase {S R : SSet.{u}} (e : S ⟶ emptyBase.{u} ⊗ N(Fin∗))
    (f g : S ⟶ R) : f = g := by
  ext n x
  exact (AsSmall.down.obj ((e.app n x).1.obj 0)).as.elim0

/-- Degenerate witness of `CMonSmashProduct`: over the empty base `N(∅)`, `∗ ^ ∗ = ∗`. -/
def emptyBaseSmashProduct :
    CMonSmashProduct (𝟙 (emptyBase.{u} ⊗ N(Fin∗))) (𝟙 (emptyBase.{u} ⊗ N(Fin∗))) where
  total := emptyBase ⊗ N(Fin∗)
  proj := 𝟙 _
  proj_isCMonValued := isCMonValued_of_isIso _
  pairing := ⟨pairingBase _ _, Category.comp_id _⟩
  exists_factor Z _ ν := ⟨fst _ _ ≫ fromEmptyNerve _, hom_ext_of_to_emptyBase (𝟙 _) _ _, by
    convert homotopicOver_refl Z ν.map using 1
    exact hom_ext_of_to_emptyBase (pairingBase _ _) _ _⟩
  unique Z _ f g _ _ _ := by
    rw [hom_ext_of_to_emptyBase (𝟙 _) f g]
    exact homotopicOver_refl _ _

/-- A homotopy `f ≃ g` postcomposed with `k`. -/
def homotopyPostcomp {A B C : SSet.{u}} {f g : A ⟶ B} (H : Homotopy f g) (k : B ⟶ C) :
    Homotopy (f ≫ k) (g ≫ k) :=
  RelativeMorphism.Homotopy.postcomp H (RelativeMorphism.botEquiv.symm k)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- The first projection of `G^* X` carries a homotopy over `G^* X` to one over `X`. -/
theorem homotopicOver_restrictCMon_fst {Q Q' S : SSet.{u}} (G : Q' ⟶ Q) (X : S ⟶ Q ⊗ N(Fin∗))
    {A : SSet.{u}} {a b : A ⟶ pullback X (G ▷ N(Fin∗))}
    (h : HomotopicOver (restrictCMon G X) a b) :
    HomotopicOver X (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨homotopyPostcomp H (pullback.fst _ _), ?_⟩
  change (H.h ≫ pullback.fst _ _) ≫ X = _
  simp only [restrictCMon] at hH
  rw [Category.assoc, pullback.condition, ← Category.assoc, hH, Category.assoc,
    Category.assoc, Category.assoc, ← pullback.condition]

/-- The covariant pushforward `T ⟶ Q' × N(Fin∗) ⟶ Q × N(Fin∗)` along `G`, with unit
`(𝟙, Y) : T ⟶ G^* G_! Y`, is `G_! Y` whenever it is `CMon`-valued (e.g. for `G = 𝟙`). -/
def leftKanExtensionOfComp {Q Q' T : SSet.{u}} (G : Q' ⟶ Q) (Y : T ⟶ Q' ⊗ N(Fin∗))
    (hY : IsCMonValued (Y ≫ G ▷ N(Fin∗))) : CMonLeftKanExtension G Y where
  total := T
  proj := Y ≫ G ▷ N(Fin∗)
  proj_isCMonValued := hY
  unit := pullback.lift (𝟙 T) Y (Category.id_comp _)
  unit_proj := pullback.lift_snd _ _ _
  exists_factor X _ φ hφ := by
    simp only [restrictCMon] at hφ
    refine ⟨φ ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, reassoc_of% hφ], ?_⟩
    rw [show pullback.lift (𝟙 T) Y (Category.id_comp _) ≫ restrictCMonMap G _ _ = φ by
      apply pullback.hom_ext
      · rw [restrictCMonMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          Category.id_comp]
      · rw [restrictCMonMap, Category.assoc, pullback.lift_snd, pullback.lift_snd, hφ]]
    exact homotopicOver_refl _ _
  unique {S} X _ ψ ψ' hψ hψ' h := by
    have e : ∀ (χ : T ⟶ S) (hχ : χ ≫ X = Y ≫ G ▷ N(Fin∗)),
        (pullback.lift (𝟙 T) Y (Category.id_comp _) ≫ restrictCMonMap G χ hχ) ≫
          pullback.fst _ _ = χ := fun χ hχ => by
      rw [restrictCMonMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.id_comp]
    have h' := homotopicOver_restrictCMon_fst G X h
    rwa [e, e] at h'

/-- Degenerate witness of `CMonLeftKanExtension`: over `Δ⁰`, `𝟙_! ∗ = ∗` for the zero functor. -/
def pointLeftKanExtensionId :
    CMonLeftKanExtension (𝟙 (Δ[0] : SSet.{u})) (𝟙 ((Δ[0] : SSet.{u}) ⊗ N(Fin∗))) :=
  leftKanExtensionOfComp _ _ (by
    rw [id_whiskerRight, Category.comp_id]
    exact isCMonValued_of_isIso _)

end CartierDualitySanity

namespace SegalRepSanity

open TypeCat

/-- The represented `Γ`-set `⟨n⟩ ↦ Fin∗(⟨1⟩, ⟨n⟩) = {∗, 1, …, n}`. -/
def repGamma : AsSmall.{0} FinBasedSet.Skel ⥤ Type where
  obj P := Option (Fin ((AsSmall.down : AsSmall.{0} FinBasedSet.Skel ⥤ FinBasedSet.Skel).obj P))
  map f := ↾(AsSmall.down.map f).hom.hom.toFun

/-- The category of elements of `repGamma`. -/
abbrev RepElts := repGamma.Elements

/-- A morphism of `∫ repGamma` over an identity is an identity. -/
theorem eq_of_map_eq_eqToHom {a b : RepElts} (m : a ⟶ b) (h : a.1 = b.1)
    (hm : (CategoryOfElements.π repGamma).map m = eqToHom h) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  dsimp only at h
  subst h
  have h2 := m.2
  simp only [eqToHom_refl] at hm
  change m.1 = 𝟙 a1 at hm
  rw [hm, repGamma.map_id] at h2
  change a2 = b2 at h2
  rw [h2]

/-- The vertices of the edge `yonedaEquiv.symm s` of a nerve. -/
theorem vertex_eq {C : Type} [Category.{0} C] (s : ComposableArrows C 1) (i : Fin 2) :
    (yonedaEquiv.symm s : Δ[1] ⟶ nerve C).app _ (stdSimplex.obj₀Equiv.symm i) =
      ComposableArrows.mk₀ (s.obj i) :=
  ComposableArrows.ext₀ rfl

/-- A constant edge of `N(Fin∗)` is the identity arrow. -/
theorem const_vertex (y : (nerve (AsSmall.{0} FinBasedSet.Skel)) _⦋0⦌) :
    yonedaEquiv (const y : Δ[1] ⟶ _) = ComposableArrows.mk₁ (𝟙 (y.obj 0)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact (y.map_id 0).trans rfl

/-- An edge of `N(∫ repGamma)` over a degenerate edge has equal ends. -/
theorem const_comp_eq_of_over_const (ε : Δ[1] ⟶ nerve RepElts)
    (y : (nerve (AsSmall.{0} FinBasedSet.Skel)) _⦋0⦌)
    (h : ε ≫ nerveMap (CategoryOfElements.π repGamma) = const y) :
    (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ ε =
      const (stdSimplex.obj₀Equiv.symm 1) ≫ ε := by
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective ε
  rw [const_comp, const_comp]
  congr 1
  refine (vertex_eq s 0).trans (Eq.trans (congrArg ComposableArrows.mk₀ ?_) (vertex_eq s 1).symm)
  have hs := congrArg yonedaEquiv h
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, const_vertex] at hs
  have hm : (CategoryOfElements.π repGamma).map (s.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
      = _ := Functor.congr_hom hs (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact eq_of_map_eq_eqToHom (s.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    ((Functor.congr_obj hs 0).trans (Functor.congr_obj hs 1).symm) (by
      rw [hm]; simp only [ComposableArrows.mk₁_map]; erw [Category.id_comp, eqToHom_trans]; rfl)

/-- A morphism of `∫ repGamma` over `φ` acts by `φ` on the element. -/
theorem exists_of_map_eq {a b : RepElts} (m : a ⟶ b) {P P' : AsSmall.{0} FinBasedSet.Skel}
    (φ : P ⟶ P') (h0 : a.1 = P) (h1 : b.1 = P')
    (hm : (CategoryOfElements.π repGamma).map m = eqToHom h0 ≫ φ ≫ eqToHom h1.symm) :
    ∃ x, a = ⟨P, x⟩ ∧ b = ⟨P', repGamma.map φ x⟩ := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  dsimp only at h0 h1
  subst h0 h1
  have h2 := m.2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hm
  change m.1 = φ at hm
  rw [hm] at h2
  change (repGamma.map φ) a2 = b2 at h2
  subst h2
  exact ⟨a2, rfl, rfl⟩

/-- An edge of `N(∫ repGamma)` over the edge `φ : P ⟶ P'` of `N(Fin∗)` acts by `φ`. -/
theorem exists_of_over_edge (ε : Δ[1] ⟶ nerve RepElts) {P P' : AsSmall.{0} FinBasedSet.Skel}
    (φ : P ⟶ P')
    (h : ε ≫ nerveMap (CategoryOfElements.π repGamma) =
      yonedaEquiv.symm (ComposableArrows.mk₁ φ)) :
    ∃ x, (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ ε =
        const (ComposableArrows.mk₀ ⟨P, x⟩) ∧
      (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ ε =
        const (ComposableArrows.mk₀ ⟨P', repGamma.map φ x⟩) := by
  obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective ε
  have hs := congrArg yonedaEquiv h
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at hs
  have hm : (CategoryOfElements.π repGamma).map (s.map (homOfLE (show (0 : Fin 2) ≤ 1 by
      decide))) = _ := Functor.congr_hom hs (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  obtain ⟨x, hx0, hx1⟩ := exists_of_map_eq (s.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) φ
    (Functor.congr_obj hs 0) (Functor.congr_obj hs 1) (by
      rw [hm]; rfl)
  refine ⟨x, ?_, ?_⟩
  · rw [const_comp]; congr 1; exact (vertex_eq s 0).trans (congrArg _ hx0)
  · rw [const_comp]; congr 1; exact (vertex_eq s 1).trans (congrArg _ hx1)

/-- `N(Fin∗)` in universe `0`. -/
abbrev N0 : SSet.{0} := nerve (AsSmall.{0} FinBasedSet.Skel)

/-- The represented `Γ`-set, unstraightened over `Δ⁰ × N(Fin∗)`. -/
def repProj : nerve RepElts ⟶ (Δ[0] : SSet.{0}) ⊗ N0 :=
  lift (stdSimplex.isTerminalObj₀.from _) (nerveMap (CategoryOfElements.π repGamma))

/-- A point of a section space as a map out of `K`. -/
def secMap {K : SSet.{0}} {c : K ⟶ N0} (w : Δ[0] ⟶ sectionSpace repProj c) : K ⟶ nerve RepElts :=
  lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (w ≫ pullback.fst _ _)

/-- A family of sections lies over `Q × c`. -/
theorem uncurry_over {K A : SSet.{0}} {c : K ⟶ N0} (w : A ⟶ sectionSpace repProj c) :
    uncurry (w ≫ pullback.fst _ _) ≫ repProj =
      K ◁ (w ≫ pullback.snd _ _) ≫ lift (snd _ _) (fst _ _ ≫ c) := by
  rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
    uncurry_natural_left, uncurry_curry]

/-- A section over `c` lies over `c`. -/
theorem secMap_over {K : SSet.{0}} {c : K ⟶ N0} (w : Δ[0] ⟶ sectionSpace repProj c) :
    secMap w ≫ nerveMap (CategoryOfElements.π repGamma) = c := by
  have e : nerveMap (CategoryOfElements.π repGamma) = repProj ≫ snd _ _ := by
    rw [repProj, lift_snd]
  rw [e, secMap, Category.assoc, reassoc_of% (uncurry_over w), lift_snd, whiskerLeft_fst_assoc,
    lift_fst_assoc, Category.id_comp]

/-- Restricting a section along `i` precomposes with `i`. -/
theorem secMap_restrict {K K' : SSet.{0}} (i : K' ⟶ K) {c : K ⟶ N0}
    (w : Δ[0] ⟶ sectionSpace repProj c) :
    secMap (w ≫ sectionRestrict repProj i c) = i ≫ secMap w := by
  rw [secMap, secMap, Category.assoc, sectionRestrict, pullback.lift_fst, ← Category.assoc,
    uncurry_pre_app, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The element `1 ∈ Fin∗(⟨1⟩, ⟨1⟩)`. -/
abbrev one1 : RepElts :=
  ⟨AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ)), (some (0 : Fin 1) : Option (Fin 1))⟩

/-- The leg section `(1, 1)` at `n = 2`. -/
def legFunctor : AsSmall.{0} (Discrete (Fin 2)) ⥤ RepElts := (Functor.const _).obj one1

/-- The leg section lies over the legs of the Segal cone. -/
theorem legFunctor_over : nerveMap legFunctor ≫ nerveMap (CategoryOfElements.π repGamma) =
    segalLegs.{0} 2 ≫ segalConeNerve.{0} 2 :=
  rfl

/-- A vertex is determined by its constant map. -/
theorem const_injective {X : SSet.{0}} {x y : X _⦋0⦌} (h : (const x : Δ[0] ⟶ X) = const y) :
    x = y := by
  have h' := congrArg yonedaEquiv h
  rwa [yonedaEquiv_const, yonedaEquiv_const] at h'

/-- Evaluating a path of sections at an end and a vertex. -/
theorem const_lift_uncurry {K S : SSet.{0}} (k : K _⦋0⦌) (t : Δ[0] ⟶ Δ[1])
    (φ : Δ[1] ⟶ (ihom K).obj S) :
    t ≫ lift (const k) (𝟙 Δ[1]) ≫ uncurry φ =
      const k ≫ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (t ≫ φ) := by
  rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [comp_lift, lift_fst, Category.assoc, whiskerLeft_fst, comp_const,
      Category.comp_id]
  · simp only [comp_lift, lift_snd, Category.assoc, whiskerLeft_snd, Category.comp_id]
    rw [lift_snd_assoc, stdSimplex.isTerminalObj₀.hom_ext (const k ≫ _) (𝟙 _),
      Category.id_comp]

/-- Non-instance (Segal condition at `n = 2`): the represented `Γ`-set
`⟨n⟩ ↦ Fin∗(⟨1⟩, ⟨n⟩)`, a left fibration satisfying the condition for `n ≤ 1`, is not
`CMon`-valued, since `Fin∗(⟨1⟩, ⟨2⟩)` has 3 points and `Fin∗(⟨1⟩, ⟨1⟩)²` has 4: the leg section
`(1, 1)` is not the restriction of a cone section, and homotopies over the base in the section
space are trivial. Catches a Segal condition restricted to `n ≤ 1` or with wrong legs.
Catalogue: ht-not-smash-product-notation-x-y-for-e-spaces. -/
theorem not_isCMonValued_repProj : ¬ IsCMonValued repProj := by
  intro hX
  obtain ⟨-, g, -, -, H, -⟩ := hX.2 2
  let v : Δ[0] ⟶ sectionSpace repProj (segalLegs 2 ≫ segalConeNerve 2) :=
    pullback.lift (curry (fst _ _ ≫ nerveMap legFunctor)) (𝟙 _) (by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, Category.id_comp, uncurry_curry]
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, Category.assoc, repProj, lift_snd, lift_snd, legFunctor_over])
  have hv : secMap v = nerveMap legFunctor := by
    rw [secMap, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]
  let Hv := lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ v) (𝟙 Δ[1]) ≫ H.h
  have hH0 : (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ Hv =
      v ≫ g ≫ sectionRestrict repProj (segalLegs 2) (segalConeNerve 2) := by
    rw [← H.h₀, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp, Category.assoc,
        ι₀_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₀_snd, comp_const]
  have hH1 : (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ Hv = v := by
    conv_rhs => rw [← Category.comp_id v, ← H.h₁, ← Category.assoc]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp, Category.assoc,
        ι₁_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₁_snd, comp_const]
  let apex : nerve (AsSmall.{0} (WithInitial (Discrete (Fin 2)))) _⦋0⦌ :=
    ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)
  have key : ∀ k : Fin 2, ∃ a, (const apex : Δ[0] ⟶ _) ≫ secMap (v ≫ g) =
      const (ComposableArrows.mk₀ ⟨AsSmall.up.obj (show FinBasedSet.Skel from (2 : ℕ)), a⟩) ∧
      (FinBasedSet.rho 2 k).hom.hom.toFun a = some 0 := by
    intro k
    let legk : nerve (AsSmall.{0} (Discrete (Fin 2))) _⦋0⦌ :=
      ComposableArrows.mk₀ (AsSmall.up.obj ⟨k⟩)
    have hleg : (const legk : Δ[0] ⟶ _) ≫
        secMap (v ≫ g ≫ sectionRestrict repProj (segalLegs 2) (segalConeNerve 2)) =
        const (ComposableArrows.mk₀ one1) := by
      let Ψ := lift (const legk) (𝟙 Δ[1]) ≫ uncurry (Hv ≫ pullback.fst _ _)
      have hΨ : Ψ ≫ nerveMap (CategoryOfElements.π repGamma) =
          const ((segalLegs 2 ≫ segalConeNerve 2).app _ legk) := by
        have e : nerveMap (CategoryOfElements.π repGamma) = repProj ≫ snd _ _ := by
          rw [repProj, lift_snd]
        rw [e, Category.assoc, reassoc_of% (uncurry_over Hv), lift_snd, whiskerLeft_fst_assoc,
          lift_fst_assoc, const_comp]
      have := const_comp_eq_of_over_const Ψ _ hΨ
      rw [const_lift_uncurry, const_lift_uncurry] at this
      simp only [reassoc_of% hH0, reassoc_of% hH1] at this
      refine Eq.trans this ?_
      change const legk ≫ secMap v = _
      rw [hv, const_comp]
      rfl
    let ek : Δ[1] ⟶ nerve (AsSmall.{0} (WithInitial (Discrete (Fin 2)))) :=
      yonedaEquiv.symm (ComposableArrows.mk₁
        (AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of (Discrete.mk k)))))
    have hek : ek ≫ segalConeNerve 2 = yonedaEquiv.symm (ComposableArrows.mk₁
        (AsSmall.up.map (FinBasedSet.rho 2 k))) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact nerveMap_app_mk₁ _ _
    obtain ⟨x, hx0, hx1⟩ := exists_of_over_edge (ek ≫ secMap (v ≫ g)) _
      (by rw [Category.assoc, secMap_over, hek])
    refine ⟨x, ?_, ?_⟩
    · rw [← hx0, ← Category.assoc, const_comp (stdSimplex.obj₀Equiv.symm 0) ek]
      congr 2
    · have h1 : (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ ek ≫ secMap (v ≫ g) =
          (const legk : Δ[0] ⟶ _) ≫
            secMap (v ≫ g ≫ sectionRestrict repProj (segalLegs 2) (segalConeNerve 2)) := by
        rw [← Category.assoc v g, secMap_restrict, ← Category.assoc, ← Category.assoc,
          const_comp (stdSimplex.obj₀Equiv.symm 1) ek, const_comp legk (segalLegs 2)]
        congr 2
      rw [h1, hleg] at hx1
      have h2 := congrArg (fun s : ComposableArrows RepElts 0 => s.obj 0) (const_injective hx1)
      exact (eq_of_heq (Sigma.mk.inj_iff.1 h2).2).symm
  obtain ⟨a, ha, h0⟩ := key 0
  obtain ⟨b, hb, h1⟩ := key 1
  rw [ha] at hb
  have hab := congrArg (fun s : ComposableArrows RepElts 0 => s.obj 0) (const_injective hb)
  have hab' : a = b := eq_of_heq (Sigma.mk.inj_iff.1 hab).2
  subst hab'
  have hρ : ∀ a : Option (Fin 2), (FinBasedSet.rho 2 0).hom.hom.toFun a = some 0 →
      (FinBasedSet.rho 2 1).hom.hom.toFun a = some 0 → False := by
    decide
  exact hρ a h0 h1

end SegalRepSanity

end SSet

