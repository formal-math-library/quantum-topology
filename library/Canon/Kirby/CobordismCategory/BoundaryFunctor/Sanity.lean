/-
Tests for the category of relative cobordisms and the front boundary functor.
-/
import Canon.Kirby.CobordismCategory.BoundaryFunctor
import Canon.Kirby.HandlebodyGenerators.Sanity
import Canon.Lemmas.CategoryTheory.BPHopf.Transfer
import Canon.Lemmas.CategoryTheory.BPHopf.TrivialRibbon
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.MatchedCollars
import Canon.Lemmas.Kirby.Handlebody.TradeFactor
import Canon.Lemmas.StatementNotions.RelativeHandlebody.BaseCobordism
import Canon.StatementNotions.FrontBoundary.Sanity
import Canon.StatementNotions.PresentedCobordism.Sanity
import Canon.StatementNotions.RelativeCobordismCat.Sanity

/-!
# Tests for relative cobordisms and the front boundary functor

The second morphism of a composite is glued on top of the first, and a sum has its first summand on
the left.  The identities are the products, and the handlebodies `M_{s,t}` and the cubes `T_{s,t}`
with handles and tunnels are morphisms.  The front boundary functor is the only functor that takes
every 2-handlebody to what its Kirby tangles present.  It does not see blow-ups and trades, and it
sees a 2-handle of framing zero.  It takes the braiding to the exchange of two surfaces, which is no
symmetry, and the Hopf algebra on the solid torus to one on the punctured torus.
-/

noncomputable section

open CategoryTheory MonoidalCategory FurtherTheory FiniteTypeFoundations Set StatementNotions
open Kirby.HandlebodyCat (antipodeHandle cointegralHandle comulHandle counitHandle integralHandle
  mulHandle ofDiagram representatives ribbonHandle unitHandle)
open StatementNotions.RelativeCobordismCat (of)

namespace Kirby.BoundaryFunctorTests

variable {X Y : HandlebodyCat}

/-- The surface of genus `g` with one boundary circle, as the front boundary of a handlebody. -/
abbrev surface (g : ℕ) : CobordismCat :=
  boundaryFunctor.obj ⟨g⟩

/-! ### The category of relative cobordisms -/

/-- Relative cobordisms, with their gluing, are the category `RelativeCobordismCat`. -/
theorem cobordismCat_eq : Cat.of CobordismCat = RelativeCobordismCat :=
  rfl

/-- **The second morphism is glued on top of the first.** -/
theorem comp_mk {s t u : ℕ} {M : Cobordism t s} {N : Cobordism u t} {P : Cobordism u s}
    (h : Cobordism.IsComposite N M P) :
    CategoryStruct.comp (X := surface s) (Y := surface t) (Z := surface u) (CobordismClass.mk M)
      (CobordismClass.mk N) = CobordismClass.mk P :=
  CobordismClass.comp_mk h

/-- **The sum is the boundary connected sum**, with the first summand on the left. -/
theorem tensor_mk {s t u v : ℕ} {M : Cobordism t s} {N : Cobordism v u}
    {P : Cobordism (t + v) (s + u)} (h : Cobordism.IsTensor M N P) :
    tensorHom (X₁ := surface s) (Y₁ := surface t) (X₂ := surface u) (Y₂ := surface v)
      (CobordismClass.mk M) (CobordismClass.mk N) = CobordismClass.mk P :=
  CobordismClass.tensor_mk h

/-- **A twisted handle beside the identity** is the left one of two handles. -/
theorem twist_tensor_id {N : Cobordism 1 1} {Q : Cobordism 2 2} (hN : IsTwistCylinder 0 N)
    (hQ : IsTwistCylinder 0 Q) :
    cobordismMonoidal.tensorHom (X₁ := of 1) (Y₁ := of 1) (X₂ := of 1) (Y₂ := of 1)
      (CobordismClass.mk N) (𝟙 (of 1)) = CobordismClass.mk Q :=
  RelativeCobordismCatSanity.twist_tensor_id hN hQ

/-- **Composition is not commutative**: mapping cylinders of a punctured torus need not commute. -/
theorem exists_comp_ne : ∃ a b : surface 1 ⟶ surface 1, a ≫ b ≠ b ≫ a :=
  RelativeCobordismCatSanity.exists_comp_ne

/-- **The identity is the product** `F_s × [-1, 1]`, with the boundary that it has, and no other
cobordism. -/
theorem id_eq_mk_iff {s : ℕ} {M : Cobordism s s} : 𝟙 (surface s) = CobordismClass.mk M ↔
    ∃ e : M.carrier ≃ₜ standardSurface s × Icc (-1 : ℝ) 1,
      (∀ x, e (M.top x) = (x, ⟨1, by simp⟩)) ∧ (∀ x, e (M.bottom x) = (x, ⟨-1, by simp⟩)) ∧
        ∀ p, ((e (M.side p)).1 : Space) = !₂[(p : Space) 0, (p : Space) 1, 0] ∧
          ((e (M.side p)).2 : ℝ) = (p : Space) 2 := by
  have hs : ∀ p : sideFaces, ((productParam s (modelSide s s p)).1 : Space) =
      !₂[(p : Space) 0, (p : Space) 1, 0] ∧
        ((productParam s (modelSide s s p)).2 : ℝ) = (p : Space) 2 := fun p => by
    have h2 : productHeight p = (p : Space) 2 := productHeight_side p.2
    refine ⟨(productParam_apply_fst _).trans ?_, (productParam_apply_snd _).trans h2⟩
    change (p : Space) - productHeight p • vertical = _
    ext k; fin_cases k <;> simp [vertical, h2]
  constructor
  · intro h
    have h' : CobordismClass.mk (Cobordism.identity s) = CobordismClass.mk M := h
    obtain ⟨F, hF, -⟩ := Cobordism.equivalent_of_mk_eq h'
    obtain ⟨e, he⟩ : ∃ e : M.carrier ≃ₜ standardSurface s × Icc (-1 : ℝ) 1,
        ∀ p, e (M.param p) = productParam s p :=
      ⟨F.symm, fun p => F.symm_apply_eq.2 (hF p).symm⟩
    refine ⟨e, fun x => (he _).trans (productParam_top x),
      fun x => (he _).trans (productParam_bottom x), fun p => ?_⟩
    rw [show e (M.side p) = _ from he _]
    exact hs p
  · rintro ⟨e, ht, hb, hsi⟩
    refine (Quot.sound (Cobordism.equivalent_of_homeomorph (N := Cobordism.identity s) e ?_)).symm
    rintro ⟨_, (⟨x, hx, rfl⟩ | hp) | ⟨x, hx, rfl⟩⟩
    · exact (ht ⟨x, hx⟩).trans (productParam_top ⟨x, hx⟩).symm
    · exact Prod.ext (Subtype.ext ((hsi ⟨_, hp⟩).1.trans (hs ⟨_, hp⟩).1.symm))
        (Subtype.ext ((hsi ⟨_, hp⟩).2.trans (hs ⟨_, hp⟩).2.symm))
    · exact (hb ⟨x, hx⟩).trans (productParam_bottom ⟨x, hx⟩).symm

/-- **All surfaces `F_s` have one boundary**, the rim of the square. -/
theorem image_boundary_surface (s : ℕ) :
    (↑) '' TopManifold.manifoldBoundary 2 (standardSurface s) =
      {q : Space | max |q 0| |q 1| = 1 ∧ q 2 = 0} := by
  have hb : TopManifold.manifoldBoundary 2 (standardSurface s) = _ := boundary_standardSurface s
  rw [hb]
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, apply_two_of_rim x.2 hx⟩
  · rintro ⟨h, h2⟩
    have hq := sideFaces_sub_mem s (q := q) ⟨h, by rw [h2, abs_zero]; exact zero_le_one⟩
    rw [h2, zero_smul, sub_zero] at hq
    exact ⟨⟨q, hq⟩, h, rfl⟩

/-- A relative cobordism is the handlebody `M_{s,t}`, with the boundary that it has in space. -/
def IsBaseHandlebody {s t : ℕ} (M : Cobordism t s) : Prop :=
  ∃ e : M.carrier ≃ₜ baseHandlebody s t, (∀ x, (e (M.top x) : Space) = x + vertical) ∧
    (∀ x, (e (M.bottom x) : Space) = mirrored x - vertical) ∧ ∀ p, (e (M.side p) : Space) = p

/-- **The handlebody `M_{s,t}` is a relative cobordism** from `F_s` to `F_t`. -/
theorem exists_baseHandlebody (s t : ℕ) : ∃ M : Cobordism t s, IsBaseHandlebody M :=
  exists_baseCobordism s t

/-- **The cube `T_{s,t}` is a relative cobordism** from `F_s` to `F_t`: a cube with `t` tunnels in
its top face stands on a cube with `s` handles at its bottom face. -/
theorem exists_tunnelledCube (s t : ℕ) : ∃ (A : Cobordism 0 s) (B : Cobordism t 0)
    (T : Cobordism t s), IsBaseHandlebody A ∧ IsDugFrom B (standardTangle t 0) ∧
      CategoryStruct.comp (X := surface s) (Y := surface 0) (Z := surface t) (CobordismClass.mk A)
        (CobordismClass.mk B) = CobordismClass.mk T := by
  obtain ⟨A, hA⟩ := exists_baseHandlebody s 0
  obtain ⟨B, hB⟩ := exists_digging (standardTangle t 0)
  obtain ⟨T, hT⟩ := Cobordism.exists_isComposite B A
  exact ⟨A, B, T, hA, hB, comp_mk hT⟩

/-! ### Front boundaries -/

/-- **It is the front boundary functor**, and no other functor is. -/
theorem isFrontBoundary_iff {B : HandlebodyCat ⥤ RelativeCobordismCat} :
    IsFrontBoundary B ↔ B = boundaryFunctor.toFunctor := by
  have h : IsFrontBoundary boundaryFunctor.toFunctor :=
    FrontBoundarySanity.isFrontBoundary_ofValues (hF := fun f => isFrontBoundary_choose f)
  exact ⟨fun hB => FrontBoundarySanity.isFrontBoundary_unique hB h, fun e => e ▸ h⟩

/-- **The front boundary is what any Kirby tangle of the 2-handlebody presents.** -/
theorem map_eq_iff {f : X ⟶ Y} {D : KirbyDiagram (2 * X.genus) (2 * Y.genus)}
    (hD : D ∈ representatives f) (x : CobordismClass Y.genus X.genus) :
    boundaryFunctor.map f = x ↔ PresentsCobordism D x := by
  have h : PresentsCobordism D (boundaryFunctor.map f) := isFrontBoundary_choose f D hD
  exact ⟨fun e => e ▸ h, h.unique⟩

/-- Every surface is the front boundary of one handlebody. -/
theorem obj_bijective : Function.Bijective boundaryFunctor.obj :=
  ⟨fun X Y h => congrArg HandlebodyCat.mk (show X.genus = Y.genus from h),
    fun X => ⟨⟨X⟩, rfl⟩⟩

/-- **Separate unknots of framing `1` and `-1` bound the trivial cobordism.** -/
theorem map_framedUnknot (p : Bool) :
    boundaryFunctor.map (ofDiagram (g := 0) (h := 0) (.framedUnknot p)) = 𝟙 (surface 0) := by
  refine (boundaryFunctor_map_eq_of_boundaryRel ?_).trans (boundaryFunctor.map_id ⟨0⟩)
  exact .trans (.comp_congr (.deformation (.refl _)) (.comp_congr (.blowUp p)
    (.deformation (.refl _)))) (.deformation (.trans (.id_comp _) (.id_comp _)))

/-- **The front boundary of `S² × D²` is not trivial.** -/
theorem map_unknot_ne_id :
    boundaryFunctor.map (ofDiagram (g := 0) (h := 0) (.comp .cup .cap)) ≠ 𝟙 (surface 0) := fun h =>
  FrontBoundarySanity.not_of_unknot (h ▸ isFrontBoundary_choose _)

/-- **`S¹ × B³` and `S² × D²` have one front boundary**, but they are different 2-handlebodies. -/
theorem map_ring_zero :
    boundaryFunctor.map (ofDiagram (g := 0) (h := 0) (.ring 0)) =
        boundaryFunctor.map (ofDiagram (g := 0) (h := 0) (.comp .cup .cap)) ∧
      ofDiagram (g := 0) (h := 0) (.ring 0) ≠ ofDiagram (g := 0) (h := 0) (.comp .cup .cap) :=
  ⟨FrontBoundarySanity.map_ring (isFrontBoundary_iff.2 rfl),
    HandlebodyCategorySanity.dotted_ne_unknot⟩

/-- A dotted unknot may be traded for an undotted circle around the same strands. -/
theorem map_trade (g : ℕ) : boundaryFunctor.map (ofDiagram (g := g) (h := g) (.ring (2 * g))) =
    boundaryFunctor.map (ofDiagram (g := g) (h := g) (.meridianCircle (2 * g))) :=
  boundaryFunctor_map_eq_of_boundaryRel
    (.comp_congr (.deformation (.refl _)) (.comp_congr (.trade _) (.deformation (.refl _))))

/-- **The front boundary of the integral element is `M_{0,1}`**, and nothing else: the 1-handle of
the dot cancels the 2-handle of the arc. -/
theorem map_cointegralHandle_eq_iff {M : Cobordism 1 0} :
    boundaryFunctor.map cointegralHandle = CobordismClass.mk M ↔
      ∃ e : M.carrier ≃ₜ baseHandlebody 0 1, ∀ p, (e (M.param p) : Space) = p := by
  refine (map_eq_iff (IsFrontBoundary.mem_representatives ?_) _).trans
    PresentedCobordismSanity.presents_arc_through_ring_iff
  rw [← HandlebodyCat.bentHandle_ring]
  change _ = idClass 0 ≫ KirbyTangleCat.homMk _ ≫ idClass 1
  rw [HandlebodyCat.idClass_one]
  exact ((Category.id_comp _).trans KirbyTangleCat.bentRing_comp_proj).symm

/-- The unit is one arc at the top. -/
theorem tangle_unitHandle : HandlebodyCat.tangle unitHandle = KirbyTangleCat.homMk .cup := by
  change idClass 0 ≫ KirbyTangleCat.homMk .cup ≫ idClass 1 = _
  rw [HandlebodyCat.idClass_one]
  exact (Category.id_comp _).trans KirbyTangleCat.cupOne_comp_proj

/-- **The front boundary of the unit is the cube with one tunnel.** -/
theorem exists_homeomorph_of_map_unitHandle {M : Cobordism 1 0}
    (h : boundaryFunctor.map unitHandle = CobordismClass.mk M) :
    ∃ e : M.carrier ≃ₜ tunnelCube 1, ∀ q, (e (M.top q) : Space) = q :=
  PresentedCobordismSanity.presents_cup
    ((map_eq_iff (IsFrontBoundary.mem_representatives tangle_unitHandle.symm) _).1 h)

/-- **`M_{0,1}` is not the cube with one tunnel**: under the integral form, the first becomes a cube
and the second a connected sum with `S¹ × S²`. -/
theorem map_unitHandle_ne :
    boundaryFunctor.map unitHandle ≠ boundaryFunctor.map cointegralHandle := fun h => by
  have h₁ : boundaryFunctor.map (unitHandle ≫ integralHandle) = 𝟙 (surface 0) := by
    refine (boundaryFunctor.map_comp _ _).trans ((congrArg (· ≫ _) h).trans ?_)
    refine (boundaryFunctor.map_comp _ _).symm.trans ?_
    exact (congrArg boundaryFunctor.map HandlebodyCat.cointegralHandle_integral).trans
      (boundaryFunctor.map_id _)
  refine map_unknot_ne_id ((congrArg boundaryFunctor.map (HandlebodyCat.hom_ext ?_)).trans h₁)
  have h₂ : HandlebodyCat.tangle integralHandle = KirbyTangleCat.proj ≫ KirbyTangleCat.capOne := by
    change idClass 1 ≫ KirbyTangleCat.homMk .cap ≫ idClass 0 = _
    rw [HandlebodyCat.idClass_one]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  rw [HandlebodyCat.tangle_comp, tangle_unitHandle, h₂]
  change 𝟙 _ ≫ KirbyTangleCat.homMk (.comp .cup .cap) ≫ 𝟙 _ = KirbyTangleCat.cupOne ≫ _
  rw [Category.id_comp, Category.comp_id, ← Category.assoc, KirbyTangleCat.cupOne_comp_proj]
  rfl

/-! ### Sums and braidings -/

/-- **The front boundary of a sum is the sum of the front boundaries**, with no winding. -/
theorem μ_eq (X Y : HandlebodyCat) : Functor.LaxMonoidal.μ boundaryFunctor.toFunctor X Y = 𝟙 _ :=
  rfl

theorem ε_eq : Functor.LaxMonoidal.ε boundaryFunctor.toFunctor = 𝟙 _ :=
  rfl

/-- Front boundaries of sums. -/
theorem map_tensorHom {X' Y' : HandlebodyCat} (f : X ⟶ Y) (g : X' ⟶ Y') :
    boundaryFunctor.map (f ⊗ₘ g) = boundaryFunctor.map f ⊗ₘ boundaryFunctor.map g :=
  classBoundary_map_eq ((isFrontBoundary_choose f).tensor (isFrontBoundary_choose g))

/-- Front boundaries beside an identity. -/
theorem map_whisker (f : X ⟶ Y) (Z : HandlebodyCat) :
    boundaryFunctor.map (f ▷ Z) = boundaryFunctor.map f ▷ boundaryFunctor.obj Z ∧
      boundaryFunctor.map (Z ◁ f) = boundaryFunctor.obj Z ◁ boundaryFunctor.map f :=
  ⟨classBoundary_map_eq ((isFrontBoundary_choose f).whiskerRight Z),
    classBoundary_map_eq ((isFrontBoundary_choose f).whiskerLeft Z)⟩

/-- **The braiding of 2-handlebodies has the braiding of surfaces for its front boundary.** -/
theorem map_braiding (X Y : HandlebodyCat) : boundaryFunctor.map (β_ X Y).hom =
    (β_ (boundaryFunctor.obj X) (boundaryFunctor.obj Y)).hom :=
  tangleCobordism_map_braiding X Y

/-- **The braiding exchanges two surfaces**, the first in front of the second. -/
theorem isCobordismBraiding (s t : ℕ) :
    IsCobordismBraiding s t (cobordismBraided.braiding (of s) (of t)).hom :=
  isCobordismBraiding_exchangeCobordism s t

/-- **Two pairs of strands that cross present the braiding of two punctured tori**, the left pair
over the right one. -/
theorem presents_crossing : PresentsCobordism ((idDiagram 2).comp (.crossing 2 2))
    (cobordismBraided.braiding (of 1) (of 1)).hom := by
  refine (map_eq_iff (IsFrontBoundary.mem_representatives ?_) _).1 (map_braiding ⟨1⟩ ⟨1⟩)
  change _ = idClass 2 ≫ 𝟙 _ ≫ (β_ (KirbyTangleCat.mk 2) ⟨2⟩).hom ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp]
  rfl

/-- **It is no symmetry.** -/
theorem braiding_comp_self_ne :
    (β_ (surface 1) (surface 1)).hom ≫ (β_ (surface 1) (surface 1)).hom ≠ 𝟙 _ :=
  CobordismBraidingSanity.isCobordismBraiding_comp_self_ne (isCobordismBraiding 1 1)

/-- The crossing of two solid tori and the inverse crossing have different front boundaries. -/
theorem map_braiding_ne_inv : boundaryFunctor.map (β_ (HandlebodyCat.mk 1) ⟨1⟩).hom ≠
    boundaryFunctor.map (β_ (HandlebodyCat.mk 1) ⟨1⟩).inv := fun h =>
  braiding_comp_self_ne <| (congrArg₂ (· ≫ ·) ((map_braiding ⟨1⟩ ⟨1⟩).symm.trans h)
    (map_braiding ⟨1⟩ ⟨1⟩).symm).trans <|
      (boundaryFunctor.map_comp _ (β_ (HandlebodyCat.mk 1) ⟨1⟩).hom).symm.trans <|
        (congrArg boundaryFunctor.map (Iso.inv_hom_id _)).trans (boundaryFunctor.map_id _)

/-- **It is the only braiding for which the front boundary functor is braided.** -/
theorem braiding_unique {b : BraidedCategory CobordismCat}
    (h : ∀ X Y : HandlebodyCat, boundaryFunctor.map (β_ X Y).hom =
      (b.braiding (boundaryFunctor.obj X) (boundaryFunctor.obj Y)).hom) : b = cobordismBraided := by
  have e : b.braiding = cobordismBraided.braiding :=
    funext₂ fun X Y => Iso.ext ((h ⟨X⟩ ⟨Y⟩).symm.trans (map_braiding ⟨X⟩ ⟨Y⟩))
  cases b
  cases e
  rfl

/-- **The punctured torus is a BP Hopf algebra**, whose structure morphisms are the front boundaries
of those of the solid torus. -/
theorem exists_bpHopf : ∃ K : BPHopfObj (surface 1), K.HasStructureMaps
    (boundaryFunctor.map mulHandle) (boundaryFunctor.map unitHandle)
    (boundaryFunctor.map comulHandle) (boundaryFunctor.map counitHandle)
    (boundaryFunctor.map antipodeHandle) (boundaryFunctor.map ribbonHandle)
    (boundaryFunctor.map integralHandle) (boundaryFunctor.map cointegralHandle) := by
  obtain ⟨H, hH⟩ := HandlebodyGeneratorsTests.exists_bpHopf
  have mul : ∀ {X : CobordismCat} (f : X ⊗ X ⟶ X),
      𝟙 (X ⊗ X) ≫ f ≫ 𝟙 X = (𝟙 X ⊗ₘ 𝟙 X) ≫ f := by simp
  have comul : ∀ {X : CobordismCat} (f : X ⟶ X ⊗ X),
      f ≫ 𝟙 (X ⊗ X) ≫ (𝟙 X ⊗ₘ 𝟙 X) = 𝟙 X ≫ f := by simp
  have into : ∀ {X Y : CobordismCat} (f : X ⟶ Y), 𝟙 X ≫ f ≫ 𝟙 Y = f := by simp
  have out : ∀ {X Y : CobordismCat} (f : X ⟶ Y), f ≫ 𝟙 Y = 𝟙 X ≫ f := by simp
  obtain ⟨K, hK, -⟩ := BPHopfObj.exists_hasStructureMaps_of_iso boundaryFunctor.toFunctor hH
    (Iso.refl _) (mul _) (into _) (comul _) (out _) (out _) (out _) (out _) (into _)
  exact ⟨K, hK⟩

/-- **The ribbon morphism of the punctured torus is not trivial**: otherwise the braiding would be
an involution. -/
theorem map_ribbon_ne_id : boundaryFunctor.map ribbonHandle ≠ 𝟙 (surface 1) := fun h => by
  obtain ⟨K, -, -, -, -, -, e, -⟩ := exists_bpHopf
  refine braiding_comp_self_ne ?_
  have hβ := K.braiding_eq_inv (e.trans h)
  exact (congrArg (· ≫ _) hβ).trans (Iso.inv_hom_id _)

/-- **The second summand lies on the right**: a curl in the right one of two solid tori changes the
front boundary otherwise than a curl in the left one. -/
theorem map_whiskerLeft_ne : boundaryFunctor.map (HandlebodyCat.mk 1 ◁ ribbonHandle) ≠
    boundaryFunctor.map ribbonHandle ▷ surface 1 := fun h => by
  obtain ⟨K, -, -, -, -, -, e, -⟩ := exists_bpHopf
  have hw := (map_whisker ribbonHandle ⟨1⟩).2.symm.trans h
  exact map_ribbon_ne_id (e.symm.trans (K.ribbon_eq_id (e ▸ hw)))

end Kirby.BoundaryFunctorTests

end
