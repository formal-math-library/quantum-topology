import Canon.AlgebraicGeometry.Adic.PreAdicYoneda
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Valuation.LocalSubring

open CategoryTheory Limits Opposite Topology

universe u

namespace CompleteHuberPair

section Helpers

variable (R : Type u) [CommRing R] [TopologicalSpace R] [DiscreteTopology R]

/-- The complete Huber pair `(R, R)` of a discrete ring. -/
def ofDiscrete : CompleteHuberPair.{u} where
  carrier := R
  pair :=
    { isHuberRing := ⟨⟨⊤, isOpen_discrete _, ⊥, Submodule.fg_bot, isAdic_iff.2
        ⟨fun _ => isOpen_discrete _, fun s hs => ⟨1, by
          simp only [pow_one, Submodule.bot_coe, Set.singleton_subset_iff]
          exact mem_of_mem_nhds hs⟩⟩⟩⟩
      plus := ⊤
      isRingOfIntegralElements := ⟨isOpen_discrete _,
        isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} _ => ⟨⟨x, trivial⟩, rfl⟩⟩,
        fun _ _ U hU => ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun v hv _ _ => by
          rw [Set.mem_singleton_iff.1 hv, zero_mul]; exact mem_of_mem_nhds hU⟩⟩ }
  t2Space := inferInstance
  complete F hF hC := by
    obtain ⟨S, hS, hS'⟩ := hC {0} ((isOpen_discrete _).mem_nhds rfl)
    obtain ⟨a, ha⟩ := hF.nonempty_of_mem hS
    refine ⟨a, ?_⟩
    rw [nhds_discrete]
    exact Filter.le_pure_iff.2 (Filter.mem_of_superset hS fun x hx =>
      Set.mem_singleton_iff.2 (sub_eq_zero.1 (Set.mem_singleton_iff.1 (hS' x hx a ha))))

/-- The zero complete Huber pair `(0, 0)`. -/
def zero : CompleteHuberPair.{u} := ofDiscrete PUnit.{u+1}

/-- The unique map `(A, A⁺) → (0, 0)`. -/
def toZero (P : CompleteHuberPair.{u}) : P ⟶ zero.{u} :=
  ⟨{ toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl,
     map_zero' := rfl, map_add' := fun _ _ => rfl }, continuous_const, fun _ _ => trivial⟩

/-- `Spa(0, 0) = ∅`: the zero ring carries no valuation. -/
lemma isEmpty_spa_zero : IsEmpty (Spa zero.{u}.pair) :=
  ⟨fun x => x.1.not_vle_one_zero ((x.1.vle_total 1 1).elim id id)⟩

end Helpers

/-- Site sanity (characterisation): the identity of `(A, A⁺)` is the rational localisation at
`U(1/1) = Spa(A, A⁺)`. -/
theorem isRationalLocalization_id (P : CompleteHuberPair.{u}) :
    IsRationalLocalization (𝟙 P) {1} 1 := by
  refine ⟨by simp, fun x => ⟨fun t ht => ?_, ?_⟩, fun R f _ => ⟨f, Category.id_comp f,
    fun g hg => (Category.id_comp g).symm.trans hg⟩⟩
  · rw [Finset.mem_singleton.1 ht]
    exact (x.1.vle_total _ _).elim id id
  · simp only [id_toRingHom, RingHom.id_apply]
    exact x.1.not_vle_one_zero

/-- Site sanity (non-instance): for `A ≠ 0` the map `(A, A⁺) → (0, 0)` is not the rational
localisation at `U(1/1)`, although `Spa(0, 0) = ∅` lands in every rational subset: the identity of
`(A, A⁺)` does not factor through `0`. -/
theorem not_isRationalLocalization_toZero (P : CompleteHuberPair.{u}) [Nontrivial P.carrier] :
    ¬ IsRationalLocalization (toZero P) {1} 1 := by
  rintro ⟨-, -, h⟩
  obtain ⟨g, -, -⟩ := h P (𝟙 P) (isRationalLocalization_id P).2.1
  have h10 : (1 : P.carrier) = 0 := by
    rw [← map_one (Hom.toRingHom g), ← map_zero (Hom.toRingHom g)]
    rfl
  exact one_ne_zero h10

/-- Degenerate case: the empty family covers the zero pair, since `Spa(0, 0) = ∅`. -/
theorem bot_mem_rationalTopology_zero :
    (⊥ : Sieve (op zero.{u})) ∈ rationalTopology.{u} (op zero.{u}) := by
  unfold rationalTopology
  rw [GrothendieckTopology.mem_sInf]
  intro J hJ
  refine hJ zero ⟨PEmpty, PEmpty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    fun i => i.elim, fun x => (isEmpty_spa_zero.false x).elim, ?_⟩
  refine (le_bot_iff.1 ((Sieve.generate_le_iff _ _).2 ?_)).symm
  rintro _ _ ⟨i⟩
  exact i.elim

/-- The section of `Spa^Y(A, A⁺)` over `(B, B⁺)` given by a map `f : (A, A⁺) → (B, B⁺)`: the image
of `f` under the sheafification map. -/
noncomputable def spaYSection {P Q : CompleteHuberPair.{u}} (f : P ⟶ Q) :
    (spaY.obj (op P)).obj.obj (op (op Q)) :=
  ((sheafificationAdjunction rationalTopology (Type (u+1))).unit.app
    (yoneda.obj (op P) ⋙ uliftFunctor.{u+1})).app (op (op Q)) (ULift.up f.op)

/-- `Spa^Y` sanity (characterisation): `Spa^Y(A, A⁺)` has a section over `(A, A⁺)` itself, the
image of the identity. -/
theorem nonempty_spaY_self (P : CompleteHuberPair.{u}) :
    Nonempty ((spaY.obj (op P)).obj.obj (op (op P))) :=
  ⟨((sheafificationAdjunction rationalTopology (Type (u+1))).unit.app
    (yoneda.obj (op P) ⋙ uliftFunctor.{u+1})).app (op (op P)) (ULift.up (𝟙 (op P)))⟩

/-- For `f : (A, A⁺) → (B, B⁺)`, `Spa^Y(f)` sends the
tautological section of `Spa^Y(B, B⁺)` over `(B, B⁺)` to the section of `Spa^Y(A, A⁺)` given by `f`
(Yoneda's lemma through the sheafification map). -/
theorem spaY_map_spaYSection {P Q : CompleteHuberPair.{u}} (f : P ⟶ Q) :
    (spaY.map f.op).hom.app (op (op Q)) (spaYSection (𝟙 Q)) = spaYSection f := by
  have h := types_congr_hom (NatTrans.congr_app
    ((sheafificationAdjunction rationalTopology (Type (u+1))).unit.naturality
      (Functor.whiskerRight (yoneda.map f.op) uliftFunctor.{u+1})) (op (op Q)))
    (show (yoneda.obj (op Q) ⋙ uliftFunctor.{u+1}).obj (op (op Q)) from ULift.up (𝟙 (op Q)))
  refine h.symm.trans ?_
  exact congrArg (fun x => ((sheafificationAdjunction rationalTopology (Type (u+1))).unit.app
    (yoneda.obj (op P) ⋙ uliftFunctor.{u+1})).app (op (op Q)) x)
    (congrArg ULift.up (Category.id_comp f.op))

/-- Maps `Spa^Y(0, 0) → G` are the sections of `G` over `(0, 0)`: the sheafification adjunction
followed by Yoneda's lemma. -/
noncomputable def spaYZeroHomEquiv (G : Sheaf rationalTopology.{u} (Type (u+1))) :
    (spaY.obj (op zero.{u}) ⟶ G) ≃ G.obj.obj (op (op zero.{u})) :=
  ((sheafificationAdjunction rationalTopology.{u} (Type (u+1))).homEquiv _ G).trans
    uliftYonedaEquiv.{u+1}

/-- `Spa^Y(0, 0)` is initial: every sheaf has exactly one section over `(0, 0)`, which the empty
family covers. -/
noncomputable def isInitialSpaYZero : IsInitial (spaY.obj (op zero.{u})) :=
  @IsInitial.ofUnique _ _ _ fun G =>
    letI : Unique (G.obj.obj (op (op zero.{u}))) :=
      (Types.isTerminalEquivUnique _).toFun
        (Sheaf.isTerminalOfBotCover G _ bot_mem_rationalTopology_zero)
    (spaYZeroHomEquiv G).unique

/-- `Spa^Y` sanity (degenerate): `Spa^Y(0, 0)` is the initial (empty) sheaf, since `Spa(0, 0) = ∅`
and the empty family covers `(0, 0)`. -/
theorem nonempty_isInitial_spaY_zero : Nonempty (IsInitial (spaY.obj (op zero.{u}))) :=
  ⟨isInitialSpaYZero⟩

/-- The identity of `(A, A⁺)` as an object of the rational localisations inside `U = Spa(A, A⁺)`,
given that it is one. -/
def idLocalization (P : CompleteHuberPair.{u})
    (h : rationalLocalizationsIn P ((⊤ : TopologicalSpace.Opens (Spa P.pair)) : Set (Spa P.pair))
      (Under.mk (𝟙 P))) :
    (rationalLocalizationsIn P ((⊤ : TopologicalSpace.Opens (Spa P.pair)) :
      Set (Spa P.pair))).FullSubcategory :=
  ⟨Under.mk (𝟙 P), h⟩

/-- The identity is initial among the rational localisations. -/
def isInitialIdLocalization (P : CompleteHuberPair.{u})
    (h : rationalLocalizationsIn P ((⊤ : TopologicalSpace.Opens (Spa P.pair)) : Set (Spa P.pair))
      (Under.mk (𝟙 P))) : IsInitial (idLocalization P h) :=
  IsInitial.ofUniqueHom
    (fun k => ObjectProperty.homMk (Under.homMk k.obj.hom (Category.id_comp _)))
    (fun k m => by
      ext
      simpa [idLocalization] using Under.w m.hom)

/-- Open-immersion sanity (degenerate): an isomorphism `F ≅ Spa^Y(A, A⁺)` is an open immersion,
with `U = Spa(A, A⁺)`. -/
theorem isOpenImmersionToSpaY_of_isIso {F : Sheaf rationalTopology.{u} (Type (u+1))}
    {P : CompleteHuberPair.{u}} (f : F ⟶ spaY.obj (op P)) [IsIso f] :
    IsOpenImmersionToSpaY f :=
  ⟨⊤, coconeOfDiagramTerminal
    (isInitialIdLocalization P ⟨{1}, 1, isRationalLocalization_id P, fun _ _ => trivial⟩).op _,
    ⟨colimitOfDiagramTerminal _ _⟩,
    ⟨Over.isoMk (asIso f).symm ((IsIso.inv_hom_id f).trans (spaY.map_id (op P)).symm)⟩⟩

/-- Open-immersion sanity: the identity `Spa^Y(A, A⁺) → Spa^Y(A, A⁺)` is an open
immersion, taking `U = X`. -/
theorem isOpenImmersionToSpaY_id (P : CompleteHuberPair.{u}) :
    IsOpenImmersionToSpaY (𝟙 (spaY.obj (op P))) :=
  isOpenImmersionToSpaY_of_isIso _

/-- Open-immersion sanity (degenerate): every isomorphism of sheaves on `CAff^op` is an open
immersion in the general sense (its base changes are isomorphisms). -/
theorem isOpenImmersion_of_isIso {F G : Sheaf rationalTopology.{u} (Type (u+1))} (f : F ⟶ G)
    [IsIso f] : IsOpenImmersion f := by
  intro P g W a b h
  have := h.isIso_snd_of_isIso
  exact isOpenImmersionToSpaY_of_isIso b

/-- The identity of a sheaf on `CAff^op` is an open
immersion. -/
theorem isOpenImmersion_id (F : Sheaf rationalTopology.{u} (Type (u+1))) :
    IsOpenImmersion (𝟙 F) :=
  isOpenImmersion_of_isIso _

/-- The identity of `Spa^Y(A, A⁺)` as an open affinoid subsheaf of itself, given that it is one. -/
noncomputable def idAffinoid (P : CompleteHuberPair.{u})
    (h : openAffinoids (spaY.obj (op P)) (Over.mk (𝟙 _))) :
    (openAffinoids (spaY.obj (op P))).FullSubcategory :=
  ⟨Over.mk (𝟙 _), h⟩

/-- The identity is terminal among the open affinoid subsheaves. -/
noncomputable def isTerminalIdAffinoid (P : CompleteHuberPair.{u})
    (h : openAffinoids (spaY.obj (op P)) (Over.mk (𝟙 _))) : IsTerminal (idAffinoid P h) :=
  IsTerminal.ofUniqueHom
    (fun k => ObjectProperty.homMk (Over.homMk k.obj.hom (Category.comp_id _)))
    (fun k m => by
      ext : 2
      exact (Category.comp_id _).symm.trans (Over.w m.hom))

/-- Pre-adic sanity: `Spa^Y(A, A⁺)` is a pre-adic space. -/
theorem isPreAdicSpace_spaY (P : CompleteHuberPair.{u}) : IsPreAdicSpace (spaY.obj (op P)) :=
  have h : openAffinoids (spaY.obj (op P)) (Over.mk (𝟙 _)) :=
    ⟨⟨P, ⟨Iso.refl _⟩⟩, isOpenImmersion_id _⟩
  ⟨IsColimit.ofIsoColimit (colimitOfDiagramTerminal (isTerminalIdAffinoid P h) _)
    (Cocone.ext (Iso.refl _) fun j => Over.w ((isTerminalIdAffinoid P h).from j).hom)⟩

/-- Pre-adic sanity (characterisation): the open affinoid subsheaves of a pre-adic space are
jointly epimorphic. -/
theorem IsPreAdicSpace.hom_ext {F G : Sheaf rationalTopology.{u} (Type (u+1))}
    (hF : IsPreAdicSpace F) {f g : F ⟶ G}
    (h : ∀ X : Over F, openAffinoids F X → X.hom ≫ f = X.hom ≫ g) : f = g :=
  hF.some.hom_ext fun j => h j.obj j.property

/-- Precomposing an open immersion with an isomorphism gives an open immersion. -/
theorem IsOpenImmersion.isIso_comp {F F' G : Sheaf rationalTopology.{u} (Type (u+1))}
    (h : F' ⟶ F) [IsIso h] {f : F ⟶ G} (hf : IsOpenImmersion f) : IsOpenImmersion (h ≫ f) :=
  fun P g W a b sq => hf P g W (a ≫ h) b
    (sq.of_iso (Iso.refl _) (asIso h) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp))

/-- Postcomposing an open immersion with an isomorphism gives an open immersion. -/
theorem IsOpenImmersion.comp_isIso {F G G' : Sheaf rationalTopology.{u} (Type (u+1))}
    {f : F ⟶ G} (hf : IsOpenImmersion f) (h : G ⟶ G') [IsIso h] : IsOpenImmersion (f ≫ h) :=
  fun P g W a b sq => hf P (g ≫ inv h) W a b
    (sq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso h).symm (by simp) (by simp)
      (by simp) (by simp))

/-- Open affinoid subsheaves are closed under isomorphism in `Sheaf/G`. -/
instance isClosedUnderIsomorphisms_openAffinoids (G : Sheaf rationalTopology.{u} (Type (u+1))) :
    (openAffinoids G).IsClosedUnderIsomorphisms where
  of_iso {X Y} i hX :=
    ⟨hX.1.imp fun _ ⟨e⟩ => ⟨((Over.forget G).mapIso i).symm ≪≫ e⟩, by
      rw [← Over.w i.inv]
      exact hX.2.isIso_comp ((Over.forget G).mapIso i).inv⟩

/-- Along an isomorphism `e : F ≅ G`, the open affinoid subsheaves of `G` pull back to those of
`F`. -/
theorem openAffinoids_inverseImage_mapIso {F G : Sheaf rationalTopology.{u} (Type (u+1))}
    (e : F ≅ G) :
    (openAffinoids G).inverseImage (Over.mapIso e).functor = openAffinoids F := by
  ext X
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, h.2.comp_isIso e.hom⟩⟩
  have := h.2.comp_isIso e.inv
  simpa only [Over.mapIso_functor, Over.map_obj_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id] using this

/-- Pre-adic sanity (characterisation): being a pre-adic space is invariant under isomorphism of
sheaves on `CAff^op`. -/
theorem IsPreAdicSpace.of_iso {F G : Sheaf rationalTopology.{u} (Type (u+1))} (e : F ≅ G)
    (hF : IsPreAdicSpace F) : IsPreAdicSpace G :=
  ⟨IsColimit.ofWhiskerEquivalence
    ((Over.mapIso e).congrFullSubcategory (openAffinoids_inverseImage_mapIso e))
    (IsColimit.ofIsoColimit hF.some (Cocone.ext e fun _ => rfl))⟩

/-- Degenerate example: the initial (empty) sheaf is a pre-adic space; it is
`Spa^Y(0, 0)`, with `Spa(0, 0) = ∅`. -/
theorem isPreAdicSpace_of_isInitial {F : Sheaf rationalTopology.{u} (Type (u+1))}
    (hF : IsInitial F) : IsPreAdicSpace F :=
  (isPreAdicSpace_spaY zero).of_iso (isInitialSpaYZero.uniqueUpToIso hF)

/-- Site sanity (characterisation): `U({0}/0) = {x : |0(x)| ≤ |0(x)| ≠ 0}` is empty, so a map lands
in it exactly when the adic spectrum of its target is empty; the identity of `(A, A⁺)` lands in it
iff `Spa(A, A⁺) = ∅`. Catches a rational subset `U(T/s)` that forgets the clause `|s(x)| ≠ 0`.
Catalogue: nt-con-the-site-caff-op-of-complete-huber-pairs. -/
theorem mapsToRationalOpen_id_zero_iff (P : CompleteHuberPair.{u}) :
    MapsToRationalOpen (𝟙 P) {0} 0 ↔ IsEmpty (Spa P.pair) :=
  ⟨fun h => ⟨fun x => (h x).2 ((x.1.vle_total _ _).elim id id)⟩,
    fun h x => (h.false x).elim⟩

/-- Non-instance: if `Spa(A, A⁺)` has a point, the identity of `(A, A⁺)` does not
land in `U({0}/0) = ∅`. Catches a rational subset `U(T/s)` that forgets `|s(x)| ≠ 0`.
Catalogue: nt-con-the-site-caff-op-of-complete-huber-pairs. -/
theorem not_mapsToRationalOpen_id_zero (P : CompleteHuberPair.{u}) (x : Spa P.pair) :
    ¬ MapsToRationalOpen (𝟙 P) {0} 0 :=
  fun h => ((mapsToRationalOpen_id_zero_iff P).1 h).false x

end CompleteHuberPair

namespace CompleteHuberPair

noncomputable section

open Metric Filter

namespace PrepWitness

theorem norm_two : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  rw [show ((2 : ℚ_[2])) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
  norm_num

/-- `ℤ₂ = {|x|₂ ≤ 1}` as a valuation subring of `ℚ₂`. -/
def valuationSubring₂ : ValuationSubring ℚ_[2] :=
  { PadicInt.subring 2 with
    mem_or_inv_mem' := fun a => by
      rcases le_total ‖a‖ 1 with h | h
      · exact Or.inl h
      · exact Or.inr (show ‖a⁻¹‖ ≤ 1 by rw [norm_inv]; exact inv_le_one_of_one_le₀ h) }

/-- `2 ∈ ℤ₂`. -/
def two₂ : PadicInt.subring 2 :=
  ⟨2, by rw [PadicInt.mem_subring_iff, norm_two]; norm_num⟩

theorem mem_span_two_pow_iff (x : PadicInt.subring 2) (n : ℕ) :
    x ∈ Ideal.span {two₂} ^ n ↔ ‖(x : ℚ_[2])‖ ≤ 2⁻¹ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : ‖(c : ℚ_[2])‖ ≤ 1 := c.2
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow]
    rw [show ((two₂ : PadicInt.subring 2) : ℚ_[2]) = 2 from rfl, norm_two]
    exact mul_le_of_le_one_right (by positivity) hc
  · intro hx
    have h2 : (2 : ℚ_[2]) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    refine ⟨⟨(x : ℚ_[2]) / 2 ^ n, ?_⟩, Subtype.ext ?_⟩
    · rw [PadicInt.mem_subring_iff, norm_div, norm_pow, norm_two, div_le_one (by positivity)]
      exact hx
    · simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
      rw [show ((two₂ : PadicInt.subring 2) : ℚ_[2]) = 2 from rfl, mul_div_cancel₀ _ h2]

/-- `ℤ₂` carries the `2ℤ₂`-adic topology. -/
theorem isAdic_span_two : IsAdic (Ideal.span {two₂}) := by
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · have : ((Ideal.span {two₂} ^ n : Ideal (PadicInt.subring 2)) : Set (PadicInt.subring 2)) =
        Subtype.val ⁻¹' closedBall (0 : ℚ_[2]) (2⁻¹ ^ n) := by
      ext x
      simp only [SetLike.mem_coe, mem_span_two_pow_iff, Set.mem_preimage, mem_closedBall,
        dist_zero_right]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (by positivity)).preimage continuous_subtype_val
  · rw [nhds_subtype, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨n, fun x hx => hts (hεt ?_)⟩
    rw [SetLike.mem_coe, mem_span_two_pow_iff] at hx
    simpa only [mem_ball, ZeroMemClass.coe_zero, dist_zero_right] using hx.trans_lt hn

/-- `ℤ₂` is a ring of definition of `ℚ₂`, with ideal of definition `2ℤ₂`. -/
theorem isRingOfDefinition₂ : (PadicInt.subring 2).IsRingOfDefinition := by
  refine ⟨?_, Ideal.span {two₂}, Submodule.fg_span_singleton _, isAdic_span_two⟩
  have : (PadicInt.subring 2 : Set ℚ_[2]) = closedBall 0 1 := by
    ext x; simp only [SetLike.mem_coe, PadicInt.mem_subring_iff, mem_closedBall, dist_zero_right]
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

/-- The Huber pair `(ℚ₂, ℤ₂)`. -/
def huberPair₂ : HuberPair ℚ_[2] where
  isHuberRing := { exists_isRingOfDefinition := ⟨_, isRingOfDefinition₂⟩ }
  plus := valuationSubring₂.toSubring
  isRingOfIntegralElements := by
    refine ⟨isRingOfDefinition₂.1,
      (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := valuationSubring₂) ℚ_[2]).mp
        inferInstance, fun x hx U hU => ?_⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨ball 0 ε, ball_mem_nhds _ hε, ?_⟩
    rintro v hv _ ⟨n, rfl⟩
    have hx' : ‖x‖ ≤ 1 := hx
    apply hεU
    simp only [mem_ball, dist_zero_right, norm_mul, norm_pow] at hv ⊢
    exact (mul_le_of_le_one_right (norm_nonneg v) (pow_le_one₀ (norm_nonneg x) hx')).trans_lt hv

/-- `ℚ₂` is complete in the sense of `CompleteHuberPair`: a filter that is Cauchy for the
neighbourhoods of `0` is metrically Cauchy, hence converges. -/
theorem complete₂ (F : Filter ℚ_[2]) (hF : F.NeBot)
    (hC : ∀ V ∈ 𝓝 (0 : ℚ_[2]), ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, x - y ∈ V) : ∃ a, F ≤ 𝓝 a := by
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨hF, fun ε hε => ?_⟩)
  obtain ⟨S, hS, hS'⟩ := hC (ball 0 ε) (ball_mem_nhds _ hε)
  refine ⟨S, hS, fun x hx y hy => ?_⟩
  have := hS' x hx y hy
  rwa [mem_ball, dist_zero_right, ← dist_eq_norm] at this

end PrepWitness

/-- The complete Huber pair `(ℚ₂, ℤ₂)`: `ℚ₂` with the `2`-adic topology and `A⁺ = ℤ₂`, an object
of `CAff`.
Catalogue: nt-con-the-site-caff-op-of-complete-huber-pairs. -/
def Q₂_prepWitness : CompleteHuberPair.{0} where
  carrier := ℚ_[2]
  pair := PrepWitness.huberPair₂
  t2Space := inferInstance
  complete := PrepWitness.complete₂

/-- The morphism `(ℤ, ℤ) → (ℚ₂, ℤ₂)` of `CAff`: the canonical ring map `ℤ → ℚ₂`, continuous since
`ℤ` is discrete, sending `A⁺ = ℤ` into `ℤ₂`.
Catalogue: nt-con-the-site-caff-op-of-complete-huber-pairs. -/
def intToPadic₂_prepWitness : Hom (ofDiscrete ℤ) Q₂_prepWitness where
  toRingHom := Int.castRingHom ℚ_[2]
  continuous := continuous_of_discreteTopology (α := ℤ)
  map_plus a _ := Padic.norm_int_le_one a

end

end CompleteHuberPair

