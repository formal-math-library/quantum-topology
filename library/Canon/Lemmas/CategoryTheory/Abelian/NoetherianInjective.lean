import Canon.Lemmas.CategoryTheory.Abelian.NoetherianColimit
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Order.Shrink

/-!
# Filtered colimits of injective objects

Let `C` be a Grothendieck abelian category in which the noetherian objects separate morphisms.  An
object is injective as soon as the morphisms to it from subobjects of noetherian objects extend.  So
filtered colimits and coproducts of injective objects are injective.
-/

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- If a morphism is a monomorphism on the members of a directed family of subobjects, it is one on
some subobject that contains them. -/
theorem exists_mono_of_directed {E Q : C} (q : E ⟶ Q) {J : Type w} [Preorder J] [Nonempty J]
    [IsDirectedOrder J] {A : J → Subobject E} (hA : Monotone A) (h : ∀ j, Mono ((A j).arrow ≫ q)) :
    ∃ B : Subobject E, Mono (B.arrow ≫ q) ∧ ∀ j, A j ≤ B := by
  let F : J ⥤ MonoOver E :=
    { obj j := MonoOver.mk (A j).arrow
      map u := MonoOver.homMk (Subobject.ofLE _ _ (hA (leOfHom u))) }
  let F' : J ⥤ MonoOver Q :=
    { obj j := MonoOver.mk ((A j).arrow ≫ q)
      map u := MonoOver.homMk (Subobject.ofLE _ _ (hA (leOfHom u))) }
  let s : Cocone (F ⋙ MonoOver.forget _ ⋙ Over.forget _) := Cocone.mk E
    { app j := (A j).arrow
      naturality i j u := (Subobject.ofLE_arrow _).trans (Category.comp_id _).symm }
  have h₁ : Mono (colimit.desc _ s) :=
    IsGrothendieckAbelian.mono_of_isColimit_monoOver F (colimit.isColimit _) _ fun j =>
      colimit.ι_desc _ _
  have h₂ : Mono (colimit.desc _ s ≫ q) :=
    IsGrothendieckAbelian.mono_of_isColimit_monoOver F' (colimit.isColimit _) _ fun j =>
      colimit.ι_desc_assoc _ _ _
  refine ⟨Subobject.mk (colimit.desc _ s), ?_, fun j =>
    Subobject.le_mk_of_comm (colimit.ι (F ⋙ MonoOver.forget _ ⋙ Over.forget _) j)
      (colimit.ι_desc _ _)⟩
  rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc]
  infer_instance

/-- For a morphism `q`, there is a largest subobject on which `q` is a monomorphism. -/
theorem exists_maximal_mono {E Q : C} (q : E ⟶ Q) :
    ∃ K : Subobject E, Maximal (fun K : Subobject E => Mono (K.arrow ≫ q)) K := by
  refine (zorn_le_nonempty₀ {K : Subobject E | Mono (K.arrow ≫ q)} (fun c hc hchain y hy => ?_) ⊥
    ?_).imp fun K hK => hK.2
  · have : Nonempty (Shrink.{w} c) := ⟨equivShrink c ⟨y, hy⟩⟩
    have : IsDirectedOrder (Shrink.{w} c) := ⟨fun i j =>
      (hchain.total ((equivShrink c).symm i).2 ((equivShrink c).symm j).2).elim
        (fun h => ⟨j, h, le_rfl⟩) fun h => ⟨i, le_rfl, h⟩⟩
    obtain ⟨B, hB, h⟩ := exists_mono_of_directed q (J := Shrink.{w} c)
      (A := fun j => ((equivShrink c).symm j).1) (fun i j h => h) fun j =>
        hc ((equivShrink c).symm j).2
    exact ⟨B, hB, fun z hz => by simpa using h (equivShrink c ⟨z, hz⟩)⟩
  · exact Preadditive.mono_of_cancel_zero _ fun g _ =>
      zero_of_comp_mono (⊥ : Subobject E).arrow (by simp)

/-- **Baer's criterion**: if the noetherian objects separate morphisms, an object is injective as
soon as the morphisms to it from subobjects of noetherian objects extend. -/
theorem injective_of_isNoetherianObject (h : (isNoetherianObject (C := C)).IsSeparating) {I : C}
    (hI : ∀ {A G : C} [IsNoetherianObject G] (i : A ⟶ G) [Mono i] (f : A ⟶ I),
      ∃ g : G ⟶ I, i ≫ g = f) : Injective I := by
  have := IsGrothendieckAbelian.enoughInjectives.{w} (C := C)
  let ι := Injective.ι I
  let q := cokernel.π ι
  obtain ⟨K, hK, hmax⟩ := exists_maximal_mono.{w} q
  have hepi : Epi (K.arrow ≫ q) := by
    by_contra hK'
    have : ∃ (G : C) (_ : IsNoetherianObject G) (e : G ⟶ Injective.under I),
        e ≫ q ≫ cokernel.π (K.arrow ≫ q) ≠ 0 := by
      by_contra! h'
      exact hK' (Preadditive.epi_of_cokernel_zero (zero_of_epi_comp q (h _ _ fun G hG e => by
        rw [h' G ⟨hG⟩ e, comp_zero])))
    obtain ⟨G, hG, e, he⟩ := this
    let π := cokernel.π (K.arrow ≫ q)
    let i := kernel.ι (e ≫ q ≫ π)
    let k : kernel (e ≫ q ≫ π) ⟶ K := Abelian.monoLift (K.arrow ≫ q) (i ≫ e ≫ q) (by
      rw [Category.assoc, Category.assoc]
      exact kernel.condition (e ≫ q ≫ π))
    have hk : k ≫ K.arrow ≫ q = i ≫ e ≫ q := Abelian.monoLift_comp _ _ _
    let a : kernel (e ≫ q ≫ π) ⟶ I := Abelian.monoLift ι (i ≫ e - k ≫ K.arrow) (by
      simpa [sub_eq_zero] using hk.symm)
    have ha : a ≫ ι = i ≫ e - k ≫ K.arrow := Abelian.monoLift_comp _ _ _
    obtain ⟨a', ha'⟩ := hI i a
    let e' := e - a' ≫ ι
    have he' : e' ≫ q = e ≫ q := by simp [e', q]
    have hie : i ≫ e' = k ≫ K.arrow := by simp [e', reassoc_of% ha', ha]
    let K' := imageSubobject (biprod.desc K.arrow e')
    have hmono : Mono (K'.arrow ≫ q) := by
      refine Preadditive.mono_of_cancel_zero _ fun {T} t ht => ?_
      obtain ⟨T', τ, _, b, hb⟩ := surjective_up_to_refinements_of_epi
        (factorThruImageSubobject (biprod.desc K.arrow e')) t
      have hb' : τ ≫ t ≫ K'.arrow = (b ≫ biprod.fst) ≫ K.arrow + (b ≫ biprod.snd) ≫ e' := by
        have := hb =≫ K'.arrow
        rw [Category.assoc, Category.assoc, imageSubobject_arrow_comp] at this
        rw [this, biprod.desc_eq]
        simp
      have h₀ : (b ≫ biprod.fst) ≫ K.arrow ≫ q + (b ≫ biprod.snd) ≫ e ≫ q = 0 := by
        have := hb' =≫ q
        rw [Category.assoc, Category.assoc, ht, comp_zero, Preadditive.add_comp, Category.assoc,
          Category.assoc _ e' q, he'] at this
        exact this.symm
      have h₁ : (b ≫ biprod.snd) ≫ e ≫ q ≫ π = 0 := by
        have := h₀ =≫ π
        rw [Preadditive.add_comp, zero_comp, Category.assoc, cokernel.condition, comp_zero,
          zero_add] at this
        simpa using this
      let l : T' ⟶ kernel (e ≫ q ≫ π) := kernel.lift _ _ h₁
      have hl : (b ≫ biprod.snd) ≫ e' = (l ≫ k) ≫ K.arrow := by
        rw [← kernel.lift_ι _ _ h₁, Category.assoc, hie, Category.assoc]
      have h₂ : b ≫ biprod.fst + l ≫ k = 0 := by
        refine zero_of_comp_mono (K.arrow ≫ q) ?_
        rw [Preadditive.add_comp, Category.assoc l, hk, ← Category.assoc l, kernel.lift_ι]
        exact h₀
      refine zero_of_epi_comp τ (zero_of_comp_mono K'.arrow ?_)
      rw [Category.assoc, hb', hl, ← Preadditive.add_comp, h₂, zero_comp]
    have hle : K ≤ K' := by
      refine Subobject.le_of_factors ?_
      have := imageSubobject_factors_comp_self (f := biprod.desc K.arrow e') biprod.inl
      rwa [biprod.inl_desc] at this
    have hf : K.Factors e' := by
      refine Subobject.factors_of_le _ (hmax hmono hle) ?_
      have := imageSubobject_factors_comp_self (f := biprod.desc K.arrow e') biprod.inr
      rwa [biprod.inr_desc] at this
    refine he ?_
    rw [← Category.assoc, ← he', ← Subobject.factorThru_arrow _ _ hf, Category.assoc,
      Category.assoc, ← Category.assoc K.arrow, cokernel.condition, comp_zero]
  have : IsIso (K.arrow ≫ q) := isIso_of_mono_of_epi _
  have hS : (ShortComplex.mk ι q (cokernel.condition ι)).ShortExact :=
    { exact := ShortComplex.exact_cokernel ι }
  let σ := ShortComplex.Splitting.ofExactOfSection _ hS.exact (inv (K.arrow ≫ q) ≫ K.arrow)
    (by simp) inferInstance
  exact Retract.injective ⟨ι, σ.r, σ.f_r⟩

/-- If the noetherian objects separate morphisms, **filtered colimits of injective objects are
injective**. -/
theorem injective_of_isColimit (h : (isNoetherianObject (C := C)).IsSeparating) {J : Type w}
    [SmallCategory J] [IsFiltered J] {Y : J ⥤ C} {c : Cocone Y} (hc : IsColimit c)
    (hY : ∀ j, Injective (Y.obj j)) : Injective c.pt := by
  refine injective_of_isNoetherianObject.{w} h fun {A G} _ i _ f => ?_
  have : IsNoetherianObject A := isNoetherianObject_of_mono i
  obtain ⟨j, g, rfl⟩ := exists_comp_ι_eq_of_isNoetherianObject hc h f
  have := hY j
  exact ⟨Injective.factorThru g i ≫ c.ι.app j, by simp⟩

/-- If the noetherian objects separate morphisms, **coproducts of injective objects are
injective**. -/
theorem injective_sigma (h : (isNoetherianObject (C := C)).IsSeparating) {J : Type w} (Y : J → C)
    (hY : ∀ j, Injective (Y j)) : Injective (∐ Y) :=
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := C)
  injective_of_isColimit (J := Finset (Discrete J)) h
    (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone Y)
    fun S => Injective.of_iso (biproduct.isoCoproduct fun s : S => Y s.1.as) inferInstance

end CategoryTheory
