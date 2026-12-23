import Canon.AlgebraicGeometry.Adic.IndValuedSpace.Sanity
import Canon.AlgebraicGeometry.Adic.PreAdicYoneda.Sanity
import Canon.AlgebraicGeometry.Adic.SpaInd.PreAdic
import Canon.AlgebraicGeometry.Adic.SpaInd.Sanity
import Canon.Lemmas.AdicSpace.GlobalSections
import Canon.Lemmas.AdicSpace.DiscreteField

/-!
# Tests for pre-adic spaces

* The adic spectrum of a complete Huber pair is a pre-adic space, for example `Spa^ind(ℚ₂, ℤ₂)`.
* A morphism between adic spectra gives a *continuous* map between the rings of functions: their
  topologies are part of a pre-adic space.
* The discrete field `ℚ` with its `2`-adic valuation is an object of `(V)_ind` with one point that
  is not a pre-adic space: an adic spectrum that has this point has the trivial valuation too.
-/

noncomputable section

namespace ComplementaryLemmas.PreAdic.Sanity

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry SpaIndSanity

universe u

/-- The inclusion of an open subset is a morphism of `(V)_ind`. -/
def ofRestrict (X : IndValuedTopRingedSpace.{u}) (U : Opens X.carrier) : restrict X U ⟶ X where
  hom := X.toPresheafedSpace.ofRestrict U.isOpenEmbedding
  valuation_comap x V hx := X.valuation_map x.1
    (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V) ⟨x, hx, rfl⟩

/-- The valuation at a point depends on the point alone. -/
theorem valuation_congr (X : IndValuedTopRingedSpace.{u}) {x y : X.carrier} (h : x = y)
    (U : Opens X.carrier) (hx : x ∈ U) : X.valuation x U hx = X.valuation y U (h ▸ hx) := by
  subst h; rfl

/-- For an isomorphism of spaces with presheaves, the maps on sections are inverse to each other. -/
theorem inv_c_app_comp_hom_c_app {C : Type*} [Category C] {X Y : PresheafedSpace C} (e : X ≅ Y)
    (V : Opens X.carrier)
    (h : (Opens.map e.hom.base).obj ((Opens.map e.inv.base).obj V) = V) :
    e.inv.c.app (op V) ≫ e.hom.c.app (op ((Opens.map e.inv.base).obj V)) =
      X.presheaf.map (eqToHom h).op := by
  have hc := PresheafedSpace.congr_app e.hom_inv_id (op V)
  rw [PresheafedSpace.comp_c_app, PresheafedSpace.id_c_app] at hc
  rw [eqToHom_op]
  exact hc.trans ((congrArg (· ≫ _) (X.presheaf.map_id _)).trans (Category.id_comp _))

/-- If an isomorphism matches the valuations, so does its inverse. -/
theorem comap_inv {X Y : IndValuedTopRingedSpace.{u}}
    (e : X.toPresheafedSpace ≅ Y.toPresheafedSpace)
    (he : ∀ (x : X.carrier) (V : Opens Y.carrier) (hx : e.hom.base x ∈ V),
      (X.valuation x _ hx).comap (e.hom.c.app (op V)) = Y.valuation (e.hom.base x) V hx)
    (x : X.carrier) (V : Opens X.carrier) (hx : e.inv.base (e.hom.base x) ∈ V)
    (hx' : e.inv.base (e.hom.base x) = x) :
    (Y.valuation (e.hom.base x) ((Opens.map e.inv.base).obj V) hx).comap (e.inv.c.app (op V)) =
      X.valuation (e.inv.base (e.hom.base x)) V hx := by
  have hW : (Opens.map e.hom.base).obj ((Opens.map e.inv.base).obj V) = V := by
    rw [← Opens.map_comp_obj, ← PresheafedSpace.comp_base, e.hom_inv_id]; rfl
  rw [← he x ((Opens.map e.inv.base).obj V) hx, ← IndContinuousValuation.comap_comp,
    inv_c_app_comp_hom_c_app e V hW, valuation_congr X hx' V hx]
  exact X.valuation_map x (eqToHom hW) hx

/-- An isomorphism of ind-topologically ringed spaces that matches the valuations is an
isomorphism in `(V)_ind`. -/
def isoOfIso {X Y : IndValuedTopRingedSpace.{u}}
    (e : X.toPresheafedSpace ≅ Y.toPresheafedSpace)
    (he : ∀ (x : X.carrier) (V : Opens Y.carrier) (hx : e.hom.base x ∈ V),
      (X.valuation x _ hx).comap (e.hom.c.app (op V)) = Y.valuation (e.hom.base x) V hx) :
    X ≅ Y where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, fun y V hy => by
    have hxy : e.hom.base (e.inv.base y) = y := by
      rw [← TopCat.comp_app, ← PresheafedSpace.comp_base, e.inv_hom_id]; rfl
    obtain ⟨x, rfl⟩ : ∃ x, e.hom.base x = y := ⟨_, hxy⟩
    refine comap_inv e he x V hy ?_
    rw [← TopCat.comp_app, ← PresheafedSpace.comp_base, e.hom_inv_id]; rfl⟩
  hom_inv_id := IndValuedTopRingedSpace.Hom.ext e.hom_inv_id
  inv_hom_id := IndValuedTopRingedSpace.Hom.ext e.inv_hom_id

/-- The restriction of `X` to the whole space is `X`. -/
def restrictTopIso (X : IndValuedTopRingedSpace.{u}) : restrict X ⊤ ≅ X :=
  isoOfIso X.toPresheafedSpace.restrictTopIso (ofRestrict X ⊤).valuation_comap

/-- The adic spectrum `Spa^ind(A, A⁺)` of a complete Huber pair is a pre-adic space. -/
theorem isPreAdic_spaInd (P : CompleteHuberPair.{u}) : IsPreAdic (Spa.spaInd P.pair) :=
  fun _ => ⟨⊤, trivial, P, ⟨restrictTopIso _⟩⟩

/-- The adic spectrum `Spa^ind(ℚ₂, ℤ₂)` is a pre-adic space. -/
theorem isPreAdic_spaInd_padic :
    IsPreAdic (Spa.spaInd CompleteHuberPair.PrepWitness.huberPair₂) :=
  isPreAdic_spaInd CompleteHuberPair.Q₂_prepWitness

section Continuous

variable {A B : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [T0Space A] [CommRing B] [TopologicalSpace B]

/-- A morphism `f : Spa^ind(A, A⁺) → Spa^ind(B, B⁺)` of `(V)_ind`, for a complete sheafy pair
`(A, A⁺)`, comes with a continuous ring map `ρ : B → A` such that `|b(f(x))| = |ρ(b)(x)|`. -/
theorem exists_continuous_ringHom (P : HuberPair A) (hP : P.IsSheafy) (Q : HuberPair B)
    (f : Spa.spaInd P ⟶ Spa.spaInd Q) :
    ∃ ρ : B →+* A, Continuous ρ ∧ ∀ (x : Spa P) (a b : B),
      (show Spa Q from (IndValuedTopRingedSpace.Hom.hom f).base x).1.vle a b ↔
        x.1.vle (ρ a) (ρ b) := by
  let F := Spa.structurePresheaf P
  let G := Spa.structurePresheaf Q
  have hT := Spa.isIso_toSheafify_indPresheaf P hP
  let T : Ind.yoneda.obj (F.obj (op ⊤)) ⟶ (Spa.spaInd P).presheaf.obj (op ⊤) :=
    ((Opens.grothendieckTopology _).toSheafify (F ⋙ Ind.yoneda)).app (op ⊤)
  have hT' : IsIso T := (NatTrans.isIso_iff_isIso_app _).1 hT (op ⊤)
  let S : Ind.yoneda.obj (G.obj (op ⊤)) ⟶ (Spa.spaInd Q).presheaf.obj (op ⊤) :=
    ((Opens.grothendieckTopology _).toSheafify (G ⋙ Ind.yoneda)).app (op ⊤)
  let c : (Spa.spaInd Q).presheaf.obj (op ⊤) ⟶ (Spa.spaInd P).presheaf.obj (op ⊤) :=
    (IndValuedTopRingedSpace.Hom.hom f).c.app (op ⊤)
  obtain ⟨g, hg⟩ := Ind.yoneda.map_surjective (S ≫ c ≫ inv T)
  have hg' : S ≫ c = Ind.yoneda.map g ≫ T := by
    rw [hg, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨hbij, hopen⟩ := Spa.bijective_toStructureSections_univ P
  let E := RingEquiv.ofBijective _ hbij
  refine ⟨E.symm.toRingHom.comp (g.1.comp (Spa.toStructureSections Q _)), ?_, fun x a b => ?_⟩
  · have hE : Continuous E.symm := continuous_def.2 fun s hs => by
      have h := hopen s hs
      convert h using 1
      ext z
      constructor
      · exact fun hz => ⟨E.symm z, hz, E.apply_symm_apply z⟩
      · rintro ⟨a, ha, rfl⟩
        change E.symm (E a) ∈ s
        rwa [E.symm_apply_apply]
    exact hE.comp (g.2.comp (Spa.continuous_toStructureSections Q _))
  · have hv := congrArg (fun v => v.rel (G.obj (op ⊤)) (secMap Q ⊤))
      ((IndValuedTopRingedSpace.Hom.valuation_comap f) x ⊤ trivial)
    have h1 := spaInd_vle_iff Q ((IndValuedTopRingedSpace.Hom.hom f).base x) a b
    rw [← hv] at h1
    refine h1.symm.trans ?_
    have hs : ((Ind.inclusion _).map c).app (op _) (secMap Q ⊤) =
        ((Ind.inclusion _).map T).app (op _)
          ((Ind.yonedaCompInclusion.inv.app (F.obj (op ⊤))).app (op (G.obj (op ⊤))) g) := by
      have hn := types_congr_hom (congr_app (Ind.yonedaCompInclusion.inv.naturality g)
        (op (G.obj (op ⊤)))) (𝟙 _)
      have hg1 : (yoneda.map g).app (op (G.obj (op ⊤))) (𝟙 _) = g := Category.id_comp g
      have hm : ∀ {X₁ X₂ X₃ : Ind TopCommRingCat.{u}} (k : X₁ ⟶ X₂) (l : X₂ ⟶ X₃)
          (z : ((Ind.inclusion _).obj X₁).obj (op (G.obj (op ⊤)))),
          ((Ind.inclusion _).map l).app _ (((Ind.inclusion _).map k).app _ z) =
            ((Ind.inclusion _).map (k ≫ l)).app _ z := fun k l z => by
        rw [Functor.map_comp, NatTrans.comp_app, types_comp_apply]
      have e1 : ((Ind.inclusion _).map c).app (op (G.obj (op ⊤))) (secMap Q ⊤) =
          ((Ind.inclusion _).map (S ≫ c)).app _ (idSec Q ⊤) := hm S c _
      rw [e1, hg', ← hm]
      refine congrArg _ ?_
      refine Eq.trans ?_ (congrArg _ hg1)
      exact hn.symm
    have h2 := IndSheafify.indValuation_toSheafify_vle (F := F)
      (fun x => StalkValuation.stalkValuation x ((StalkValuation.road P).axioms x))
      (StalkValuation.road P).isOpen_vlt x ⊤ trivial (G.obj (op ⊤)) g
      (Spa.toStructureSections Q (⊤ : Opens (TopCat.of (Spa Q))) a)
      (Spa.toStructureSections Q (⊤ : Opens (TopCat.of (Spa Q))) b)
    have h3 := germ_top_vle_iff P x
      (E.symm (g (Spa.toStructureSections Q _ a))) (E.symm (g (Spa.toStructureSections Q _ b)))
    have hE : ∀ z : F.obj (op ⊤), Spa.toStructureSections P
        ((unop (op ⊤) : Opens (TopCat.of (Spa P))) : Set (Spa P)) (E.symm z) = z :=
      E.apply_symm_apply
    rw [hE, hE] at h3
    refine Iff.trans ?_ (h2.trans h3)
    refine iff_of_eq (congrArg (fun φ => (((Spa.spaInd P).valuation x ⊤ trivial).rel
      (G.obj (op ⊤)) φ).vle _ _) hs)

end Continuous

section DiscreteRationals

open ValuedPoint IndContinuousValuation IndValuedTopRingedSpace Spa.DiscreteField

/-- The field of rational numbers with the discrete topology. -/
def discreteRationals : TopCommRingCat.{0} :=
  letI : TopologicalSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := ⟨rfl⟩
  TopCommRingCat.of ℚ

instance : DiscreteTopology discreteRationals := ⟨rfl⟩

/-- The `2`-adic valuation on the discrete field of rational numbers. -/
def valuationTwo : Valuation discreteRationals (WithZero (Multiplicative ℤ)) :=
  Rat.padicValuation 2

/-- The object of `(V)_ind` with one point, whose functions are the discrete field `ℚ` and whose
valuation is the `2`-adic one. -/
def twoAdicPoint : IndValuedTopRingedSpace.{0} :=
  indValuedPoint discreteRationals valuationTwo fun _ => isOpen_discrete _

/-- The discrete field `ℚ` with its `2`-adic valuation alone is not a pre-adic space. -/
theorem not_isPreAdic_twoAdicPoint : ¬ IsPreAdic twoAdicPoint := by
  intro h
  obtain ⟨U, hU, P, ⟨e⟩⟩ := h PUnit.unit
  let f := IndValuedTopRingedSpace.Hom.hom e.hom
  let q : (restrict twoAdicPoint U).carrier := ⟨PUnit.unit, hU⟩
  let y : Spa P.pair := f.base q
  let G := Spa.structurePresheaf P.pair
  let s : G.obj (op ⊤) ⟶ (fnPresheaf discreteRationals pt).obj
      (op (U.isOpenEmbedding.isOpenMap.functor.obj ⊤)) :=
    ((Ind.inclusion _).map (f.c.app (op ⊤))).app (op _) (secMap P.pair ⊤)
  let ρ : P.carrier →+* ℚ := ((s ≫ evalHom discreteRationals pt ⟨q, trivial, rfl⟩).1.comp
    (Spa.toStructureSections P.pair _))
  have hρ : ∀ a b : P.carrier, y.1.vle a b ↔
      Rat.padicValuation 2 (ρ a) ≤ Rat.padicValuation 2 (ρ b) := by
    intro a b
    have hv := congrArg (fun v => v.rel (G.obj (op ⊤)) (secMap P.pair ⊤))
      ((IndValuedTopRingedSpace.Hom.valuation_comap e.hom) q ⊤ trivial)
    have h1 := spaInd_vle_iff P.pair y a b
    rw [← hv] at h1
    exact h1.symm
  have hc (S : Set ℚ) : IsOpen (ρ ⁻¹' S) :=
    (isOpen_discrete (α := discreteRationals) S).preimage
      ((s ≫ evalHom discreteRationals pt ⟨q, trivial, rfl⟩).2.comp
        (Spa.continuous_toStructureSections P.pair _))
  let y' : Spa P.pair := ⟨trivialRel ρ, fun b => hc {z | ¬ (z = 0 → ρ b = 0)},
    fun _ _ h => absurd ((map_one ρ).symm.trans h) one_ne_zero⟩
  have hy : y' = y := by
    have h1 : f.base ((IndValuedTopRingedSpace.Hom.hom e.inv).base y') = y' := by
      have h2 := congrArg IndValuedTopRingedSpace.Hom.hom e.inv_hom_id
      have h3 : (IndValuedTopRingedSpace.Hom.hom e.inv ≫ f).base = 𝟙 _ :=
        congrArg PresheafedSpace.Hom.base h2
      exact ConcreteCategory.congr_hom h3 y'
    rw [← h1]
    exact congrArg f.base (Subtype.ext (Subsingleton.elim (α := PUnit) _ _))
  have h12 : y'.1.vle (1 : P.carrier) 2 := fun h0 =>
    absurd ((map_ofNat ρ 2).symm.trans h0) two_ne_zero
  rw [hy, hρ, map_one, map_one, map_ofNat] at h12
  have h2 := Rat.padicValuation_self 2
  rw [Nat.cast_ofNat] at h2
  rw [h2] at h12
  exact absurd h12 (by decide)

end DiscreteRationals

end ComplementaryLemmas.PreAdic.Sanity

end
