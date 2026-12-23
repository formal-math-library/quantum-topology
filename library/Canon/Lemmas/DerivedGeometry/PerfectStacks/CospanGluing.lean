import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionDescent
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# Corepresentability from a cospan

Let `X` be left fibred over `B` and covered by two sieves with a cospan of initial vertices: the
ends of the cospan are initial in the two sieves and its apex in their intersection.  If maps out
of `X` descend to the union of the sieves, they are the compatible pairs of maps out of the two
arms.  So two left fibrations with such cospans over the same cospan of the base are equivalent
when maps between them descend, and one has a strongly initial vertex when the other has.

## Main definitions and results

* `InfinityCat.LeftLocalization.CospanLift`: a cospan over a given one.
* `InfinityCat.LeftLocalization.CospanLift.IsInitialIn`: initiality in two sieves.
* `InfinityCat.LeftLocalization.CospanLift.isWeakEquivalence_res`: maps out are compatible pairs.
* `InfinityCat.LeftLocalization.exists_isStronglyInitial_of_cospan`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.LeftLocalization

variable {B X Y Z : SSet.{u}} {g₁ g₂ : (Δ[1] : SSet.{u}) ⟶ B}

/-- A cospan in `X` over the cospan `g₁`, `g₂` of `B`. -/
structure CospanLift (g₁ g₂ : (Δ[1] : SSet.{u}) ⟶ B) (p : X ⟶ B) where
  /-- The first arm. -/
  arm₁ : (Δ[1] : SSet.{u}) ⟶ X
  /-- The second arm. -/
  arm₂ : (Δ[1] : SSet.{u}) ⟶ X
  fac₁ : arm₁ ≫ p = g₁
  fac₂ : arm₂ ≫ p = g₂
  ends : SSet.stdSimplex.δ (0 : Fin 2) ≫ arm₁ = SSet.stdSimplex.δ (0 : Fin 2) ≫ arm₂

variable (hg : SSet.stdSimplex.δ (0 : Fin 2) ≫ g₁ = SSet.stdSimplex.δ (0 : Fin 2) ≫ g₂)

/-- The compatible pairs of maps out of the two arms of a cospan of the base. -/
abbrev cospanMaps (q : Y ⟶ B) : SSet.{u} :=
  pullback (mapOver.precomp (SSet.stdSimplex.δ (0 : Fin 2))
      (rfl : SSet.stdSimplex.δ (0 : Fin 2) ≫ g₁ = _) q)
    (mapOver.precomp (SSet.stdSimplex.δ (0 : Fin 2)) hg.symm q)

namespace CospanLift

variable {p : X ⟶ B} (c : CospanLift g₁ g₂ p)

/-- Restriction of maps to the two arms. -/
def res (q : Y ⟶ B) : mapOver p q ⟶ cospanMaps hg q :=
  pullback.lift (mapOver.precomp c.arm₁ c.fac₁ q) (mapOver.precomp c.arm₂ c.fac₂ q) (by
    rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
    exact precomp_congr c.ends _ _)

/-- The start of the first arm. -/
abbrev start₁ : X _⦋0⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ c.arm₁)

/-- The start of the second arm. -/
abbrev start₂ : X _⦋0⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ c.arm₂)

/-- The common end of the arms. -/
abbrev apex : X _⦋0⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ c.arm₁)

/-- The two starts and the apex of a cospan are strongly initial in two sieves and in their
intersection. -/
structure IsInitialIn (P₁ P₂ : Set (X _⦋0⦌)) : Prop where
  closed₁ : ∀ {a b : X _⦋0⦌}, SSet.Edge a b → a ∈ P₁ → b ∈ P₁
  closed₂ : ∀ {a b : X _⦋0⦌}, SSet.Edge a b → a ∈ P₂ → b ∈ P₂
  mem₁ : c.start₁ ∈ P₁
  mem₂ : c.start₂ ∈ P₂
  mem₀ : c.apex ∈ P₁ ∩ P₂
  initial₁ : IsStronglyInitial (X := (fullSubcomplex X P₁ : SSet.{u}))
    ⟨c.start₁, (vertex_mem_fullSubcomplex_iff _).2 mem₁⟩
  initial₂ : IsStronglyInitial (X := (fullSubcomplex X P₂ : SSet.{u}))
    ⟨c.start₂, (vertex_mem_fullSubcomplex_iff _).2 mem₂⟩
  initial₀ : IsStronglyInitial (X := (fullSubcomplex X (P₁ ∩ P₂) : SSet.{u}))
    ⟨c.apex, (vertex_mem_fullSubcomplex_iff _).2 mem₀⟩

end CospanLift

/-- An arrow whose ends lie in a set of vertices, as an arrow of the full simplicial subset. -/
theorem exists_lift_arm {P : Set (X _⦋0⦌)} (e : (Δ[1] : SSet.{u}) ⟶ X)
    (h₁ : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ e) ∈ P)
    (h₀ : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ e) ∈ P) :
    ∃ t : (Δ[1] : SSet.{u}) ⟶ (fullSubcomplex X P : SSet.{u}),
      t ≫ (fullSubcomplex X P).ι = e := by
  refine ⟨SSet.Subcomplex.lift e (range_le_fullSubcomplex _ fun b ↦ ?_),
    SSet.Subcomplex.lift_ι _ _⟩
  have key : ∀ i : Fin 2,
      b = SSet.yonedaEquiv (SSet.stdSimplex.δ i) → e.app _ b ∈ P := fun i hi ↦ by
    rw [hi, ← SSet.yonedaEquiv_comp]
    fin_cases i
    exacts [h₀, h₁]
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (f.toOrderHom 0) with h | h
  · exact key 1 (SSet.stdSimplex.ext _ _ fun j ↦ by
      fin_cases j; exact h)
  · exact key 0 (SSet.stdSimplex.ext _ _ fun j ↦ by
      fin_cases j; exact h)

namespace CospanLift

variable {p : X ⟶ B} (c : CospanLift g₁ g₂ p)

/-- **Maps out of a prestack with an initial cospan are compatible pairs.** -/
theorem isWeakEquivalence_res {q : Y ⟶ B} (hq : SSet.leftFibrations q) {P₁ P₂ : Set (X _⦋0⦌)}
    (hc : c.IsInitialIn P₁ P₂)
    (hdesc : Restricts (subι p (fullSubcomplex X (P₁ ∪ P₂))) (Over.mk q)) :
    HigherCat.IsWeakEquivalence (c.res hg q) := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hq.kanComplex_mapOver g
  obtain ⟨t₁, ht₁⟩ := exists_lift_arm c.arm₁ hc.mem₁ hc.mem₀.1
  obtain ⟨t₂, ht₂⟩ := exists_lift_arm (P := P₂) c.arm₂ hc.mem₂ (c.ends ▸ hc.mem₀.2)
  let v₀ : (fullSubcomplex X (P₁ ∩ P₂) : SSet.{u}) _⦋0⦌ :=
    ⟨c.apex, (vertex_mem_fullSubcomplex_iff _).2 hc.mem₀⟩
  let v₁ : (fullSubcomplex X P₁ : SSet.{u}) _⦋0⦌ :=
    ⟨c.start₁, (vertex_mem_fullSubcomplex_iff _).2 hc.mem₁⟩
  let v₂ : (fullSubcomplex X P₂ : SSet.{u}) _⦋0⦌ :=
    ⟨c.start₂, (vertex_mem_fullSubcomplex_iff _).2 hc.mem₂⟩
  let t₀ : (Δ[0] : SSet.{u}) ⟶ (fullSubcomplex X (P₁ ∩ P₂) : SSet.{u}) :=
    SSet.yonedaEquiv.symm v₀
  have ht₀ : t₀ ≫ (fullSubcomplex X (P₁ ∩ P₂)).ι = SSet.stdSimplex.δ (0 : Fin 2) ≫ c.arm₁ :=
    (SSet.yonedaEquiv_symm_comp v₀ _).trans (Equiv.symm_apply_apply _ _)
  have ha₁ : SSet.leftAnodyne (SSet.stdSimplex.δ (1 : Fin 2) ≫ t₁) := by
    have e : SSet.stdSimplex.δ (1 : Fin 2) ≫ t₁ = SSet.yonedaEquiv.symm v₁ := by
      rw [← cancel_mono (fullSubcomplex X P₁).ι, Category.assoc, ht₁]
      exact ((SSet.yonedaEquiv_symm_comp v₁ _).trans (Equiv.symm_apply_apply _ _)).symm
    rw [e]
    exact hc.initial₁.leftAnodyne
  have ha₂ : SSet.leftAnodyne (SSet.stdSimplex.δ (1 : Fin 2) ≫ t₂) := by
    have e : SSet.stdSimplex.δ (1 : Fin 2) ≫ t₂ = SSet.yonedaEquiv.symm v₂ := by
      rw [← cancel_mono (fullSubcomplex X P₂).ι, Category.assoc, ht₂]
      exact ((SSet.yonedaEquiv_symm_comp v₂ _).trans (Equiv.symm_apply_apply _ _)).symm
    rw [e]
    exact hc.initial₂.leftAnodyne
  let sq := bicartSq_fullSubcomplex hc.closed₁ hc.closed₂
  have : Fibration (sieveRes p q sq.le₁₂) := hq.fibration_precomp _ rfl
  have : Fibration (mapOver.precomp (SSet.stdSimplex.δ (0 : Fin 2))
      (rfl : SSet.stdSimplex.δ (0 : Fin 2) ≫ g₁ = _) q) := hq.fibration_precomp _ rfl
  let α := mapOver.precomp t₁ (show t₁ ≫ (fullSubcomplex X P₁).ι ≫ p = g₁ by
    rw [reassoc_of% ht₁, c.fac₁]) q
  let β := mapOver.precomp t₂ (show t₂ ≫ (fullSubcomplex X P₂).ι ≫ p = g₂ by
    rw [reassoc_of% ht₂, c.fac₂]) q
  let γ := mapOver.precomp t₀ (show t₀ ≫ (fullSubcomplex X (P₁ ∩ P₂)).ι ≫ p =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ g₁ by rw [reassoc_of% ht₀, c.fac₁]) q
  have hα : HigherCat.IsWeakEquivalence α :=
    isWeakEquivalence_precomp_of_comp_leftAnodyne (W := Over.mk q) hq _ _ leftAnodyne_δ_one ha₁
      _ _
  have hβ : HigherCat.IsWeakEquivalence β :=
    isWeakEquivalence_precomp_of_comp_leftAnodyne (W := Over.mk q) hq _ _ leftAnodyne_δ_one ha₂
      _ _
  have hγ : HigherCat.IsWeakEquivalence γ :=
    isWeakEquivalence_precomp_leftAnodyne (W := Over.mk q) hq t₀ hc.initial₀.leftAnodyne _
  have hU := isPullback_precomp_union p (q := q) sq
  let φ : mapOver ((fullSubcomplex X (P₁ ∪ P₂)).ι ≫ p) q ⟶ cospanMaps hg q :=
    pullback.lift (sieveRes p q sq.le₂₄ ≫ α) (sieveRes p q sq.le₃₄ ≫ β) (by
      simp only [sieveRes, α, β, SSet.ArrowRetraction.precomp_comp]
      apply precomp_congr
      rw [← cancel_mono (fullSubcomplex X (P₁ ∪ P₂)).ι]
      simp only [Category.assoc, SSet.Subcomplex.homOfLE_ι]
      rw [ht₁, ht₂, c.ends])
  have hφ : HigherCat.IsWeakEquivalence φ := by
    refine Export.isWeakEquivalence_of_isPullback_cospan hα hβ hγ ?_ ?_ hU
      (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    · simp only [sieveRes, α, γ, SSet.ArrowRetraction.precomp_comp]
      apply precomp_congr
      rw [← cancel_mono (fullSubcomplex X P₁).ι]
      simp only [Category.assoc, SSet.Subcomplex.homOfLE_ι]
      rw [ht₀, ht₁]
    · simp only [sieveRes, β, γ, SSet.ArrowRetraction.precomp_comp]
      apply precomp_congr
      rw [← cancel_mono (fullSubcomplex X P₂).ι]
      simp only [Category.assoc, SSet.Subcomplex.homOfLE_ι]
      rw [ht₀, ht₂, c.ends]
  have e : c.res hg q = restr (subι p (fullSubcomplex X (P₁ ∪ P₂))) (Over.mk q) ≫ φ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [res, sieveRes, φ, α, Category.assoc, pullback.lift_fst,
        SSet.ArrowRetraction.precomp_comp]
      refine Eq.trans ?_ (SSet.ArrowRetraction.precomp_comp _ _ _ _ _).symm
      apply precomp_congr
      rw [Category.assoc]
      exact ht₁.symm
    · simp only [res, sieveRes, φ, β, Category.assoc, pullback.lift_snd,
        SSet.ArrowRetraction.precomp_comp]
      refine Eq.trans ?_ (SSet.ArrowRetraction.precomp_comp _ _ _ _ _).symm
      apply precomp_congr
      rw [Category.assoc]
      exact ht₂.symm
  rw [e]
  exact (CobordismLow.isWeakEquivalence_of_rlp fun _ _ ↦
    hdesc _ (MorphismProperty.monomorphisms.infer_property _)).comp hφ

/-- Composition with a map over the base acts on compatible pairs. -/
def pairsPostcomp {q : Y ⟶ B} {r : Z ⟶ B} (f : Y ⟶ Z) (hf : f ≫ r = q) :
    cospanMaps hg q ⟶ cospanMaps hg r :=
  pullback.map _ _ _ _ (mapOver.postcomp g₁ f hf) (mapOver.postcomp g₂ f hf)
    (mapOver.postcomp _ f hf) (by rfl) (by rfl)

/-- Restriction to the arms commutes with composition with maps over the base. -/
theorem postcomp_res {q : Y ⟶ B} {r : Z ⟶ B} (f : Y ⟶ Z) (hf : f ≫ r = q) :
    mapOver.postcomp p f hf ≫ c.res hg r = c.res hg q ≫ pairsPostcomp hg f hf := by
  refine pullback.hom_ext ?_ ?_
  · simp only [res, pairsPostcomp, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rfl
  · simp only [res, pairsPostcomp, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rfl

end CospanLift

variable {p : X ⟶ B} {q : Y ⟶ B}

open CospanLift in
/-- The component of the restriction of a composite is that of the second map pushed along. -/
theorem mapπ₀_res_comp {r : Z ⟶ B} (c : CospanLift g₁ g₂ p) (f : X ⟶ Y) (hf : f ≫ q = p)
    (h : Y ⟶ Z) (hh : h ≫ r = q) :
    SSet.π₀.mk ((c.res hg r).app _ (vertexOfMap (f ≫ h) (by rw [Category.assoc, hh, hf]))) =
      SSet.mapπ₀ (pairsPostcomp hg h hh)
        (SSet.π₀.mk ((c.res hg q).app _ (vertexOfMap f hf))) := by
  rw [SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk ?_
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (c.postcomp_res hg h hh) _)
    (vertexOfMap f hf)
  exact e

/-- **Corepresentability from a cospan.** Two left fibrations over a quasicategory have cospans
over the same cospan of the base, initial in pairs of sieves to whose unions maps into either
descend.  If one has a strongly initial vertex, so has the other. -/
theorem exists_isStronglyInitial_of_cospan [SSet.Quasicategory B] (hp : SSet.leftFibrations p)
    (hq : SSet.leftFibrations q) (c : CospanLift g₁ g₂ p) (d : CospanLift g₁ g₂ q)
    {P₁ P₂ : Set (X _⦋0⦌)} (hc : c.IsInitialIn P₁ P₂) {Q₁ Q₂ : Set (Y _⦋0⦌)}
    (hd : d.IsInitialIn Q₁ Q₂)
    (hpp : Restricts (subι p (fullSubcomplex X (P₁ ∪ P₂))) (Over.mk p))
    (hpq : Restricts (subι p (fullSubcomplex X (P₁ ∪ P₂))) (Over.mk q))
    (hqp : Restricts (subι q (fullSubcomplex Y (Q₁ ∪ Q₂))) (Over.mk p))
    (hqq : Restricts (subι q (fullSubcomplex Y (Q₁ ∪ Q₂))) (Over.mk q))
    {x : X _⦋0⦌} (hx : IsStronglyInitial x) : ∃ y : Y _⦋0⦌, IsStronglyInitial y := by
  have := hp.innerFibration
  have := hq.innerFibration
  have hg : SSet.stdSimplex.δ (0 : Fin 2) ≫ g₁ = SSet.stdSimplex.δ (0 : Fin 2) ≫ g₂ := by
    rw [← c.fac₁, reassoc_of% c.ends, c.fac₂]
  have w₁ := (c.isWeakEquivalence_res hg hq hc hpq).bijective_mapπ₀
  have w₂ := (d.isWeakEquivalence_res hg hp hd hqp).bijective_mapπ₀
  have hinv : ∀ {U V : SSet.{u}} {a : U ⟶ B} {b : V ⟶ B} (cU : CospanLift g₁ g₂ a)
      (cV : CospanLift g₁ g₂ b) (F : U ⟶ V) (hF : F ≫ b = a) (G : V ⟶ U) (hG : G ≫ a = b),
      SSet.π₀.mk ((cU.res hg b).app _ (vertexOfMap F hF)) =
        SSet.π₀.mk ((cV.res hg b).app _ (vertexOfMap (𝟙 V) (Category.id_comp _))) →
      SSet.π₀.mk ((cV.res hg a).app _ (vertexOfMap G hG)) =
        SSet.π₀.mk ((cU.res hg a).app _ (vertexOfMap (𝟙 U) (Category.id_comp _))) →
      SSet.π₀.mk ((cU.res hg a).app _ (vertexOfMap (F ≫ G) (by rw [Category.assoc, hG, hF]))) =
        SSet.π₀.mk ((cU.res hg a).app _ (vertexOfMap (𝟙 U) (Category.id_comp _))) := by
    intro U V a b cU cV F hF G hG h₁ h₂
    rw [mapπ₀_res_comp hg cU F hF G hG, h₁,
      ← mapπ₀_res_comp hg cV (𝟙 V) (Category.id_comp _) G hG, ← h₂]
    simp only [Category.id_comp]
  obtain ⟨z₁, hz₁⟩ := w₁.2
    (SSet.π₀.mk ((d.res hg q).app _ (vertexOfMap (𝟙 Y) (Category.id_comp _))))
  obtain ⟨z₂, hz₂⟩ := w₂.2
    (SSet.π₀.mk ((c.res hg p).app _ (vertexOfMap (𝟙 X) (Category.id_comp _))))
  obtain ⟨F₀, rfl⟩ := SSet.π₀.mk_surjective z₁
  obtain ⟨G₀, rfl⟩ := SSet.π₀.mk_surjective z₂
  rw [SSet.mapπ₀_mk] at hz₁ hz₂
  let F := mapOverVertex F₀
  let G := mapOverVertex G₀
  have hF : F ≫ q = p := mapOverVertex_comp F₀
  have hG : G ≫ p = q := mapOverVertex_comp G₀
  rw [← vertexOfMap_mapOverVertex F₀ hF] at hz₁
  rw [← vertexOfMap_mapOverVertex G₀ hG] at hz₂
  have hom : ∀ {U : SSet.{u}} {a : U ⟶ B} (ha : SSet.leftFibrations a) (cU : CospanLift g₁ g₂ a),
      HigherCat.IsWeakEquivalence (cU.res hg a) → ∀ (E : U ⟶ U) (hE : E ≫ a = a),
      SSet.π₀.mk ((cU.res hg a).app _ (vertexOfMap E hE)) =
        SSet.π₀.mk ((cU.res hg a).app _ (vertexOfMap (𝟙 U) (Category.id_comp _))) →
      InfinityCat.AreNaturallyEquivalent (𝟙 U) E := by
    intro U a ha cU hres E hE h
    have := ha.kanComplex_mapOver a
    have h' : SSet.π₀.mk (vertexOfMap (r := a) (𝟙 U) (Category.id_comp _)) =
        SSet.π₀.mk (vertexOfMap E hE) :=
      hres.bijective_mapπ₀.1 (by rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]; exact h.symm)
    obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy_of_mapOverEdge (SSet.exists_edge_of_π₀_eq h').some
    refine SSet.leftFibrations.areNaturallyEquivalent_of_homotopy ha H (p := a) hH ?_ ?_
    · rw [h₀]
      simp [mapOverVertex]
    · rw [h₁]
      simp [mapOverVertex]
  have e₁ := hom hp c (c.isWeakEquivalence_res hg hp hc hpp) (F ≫ G)
    (by rw [Category.assoc, hG, hF]) (hinv c d F hF G hG hz₁ hz₂)
  have e₂ := hom hq d (d.isWeakEquivalence_res hg hq hd hqq) (G ≫ F)
    (by rw [Category.assoc, hF, hG]) (hinv d c G hG F hF hz₂ hz₁)
  have := SSet.quasicategory_of_innerFibration q
  have hFe : InfinityCat.IsEquivalence F :=
    ⟨SSet.quasicategory_of_innerFibration p, SSet.quasicategory_of_innerFibration q, G, e₁, e₂.symm⟩
  exact ⟨_, hFe.isStronglyInitial_app hx⟩

end InfinityCat.LeftLocalization

end
