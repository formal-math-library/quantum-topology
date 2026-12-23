import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.InfinityCat.IndCompletionPredicate.Sanity
import Canon.InfinityCat.CoCartesian.Sanity
import Canon.InfinityCat.FilteredExtension.Sanity
import Canon.Lemmas.InfinityCat.TwoTermDiagram
import Canon.Lemmas.SSet.MapsToColimitNerve

/-!
# Tests for fibrewise Ind-completion

A diagram of partial orders gives a family over its base by ordered elements.  A natural family
of monotone maps gives a fibrewise Ind-completion when each member gives an Ind-completion and
the transition maps of the target preserve filtered colimits.  So the constant family at the
inclusion of the natural numbers in the extended natural numbers is an example.  The three
conditions on the map are each needed: transitions that drop to `0` below `⊤` and to `1` at `⊤`
do not preserve colimits, a family that commutes only up to order loses coCartesian edges, and
the identity of the constant family at the natural numbers is no Ind-completion on the fibres.
-/

namespace InfinityCat.FibrewiseIndCompletionSanity

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat.OrderedElements
  InfinityCat.TwoTermDiagram InfinityCat.IndCompletionPredicateSanity

/-- Criterion on families of partial orders: memberwise Ind-completions, commuting with
transitions that preserve filtered colimits, are a fibrewise Ind-completion. -/
theorem isFibrewiseIndCompletion_of_natural {B : Type} [Category.{0} B]
    {F G : B ⥤ PartOrd.{0}} (α : ∀ b, F.obj b →o G.obj b)
    (hα : ∀ {b b' : B} (f : b ⟶ b') (x : F.obj b), G.map f (α b x) = α b' (F.map f x))
    (hI : ∀ b, IsIndCompletion.{w} (nerveMap (α b).monotone.functor))
    (hG : ∀ {b b' : B} (f : b ⟶ b'),
      PreservesFilteredColimits.{w} (nerveMap (G.map f).hom.monotone.functor)) :
    IsFibrewiseIndCompletion.{w} (nerveMap (π F)) (nerveMap (π G))
      (nerveMap (mapLax α fun f x => (hα f x).le)) := by
  refine ⟨OrderedElements.isCoCartesianFibration_nerveMap_π F,
      OrderedElements.isCoCartesianFibration_nerveMap_π G,
    fun e he => ?_, ⟨nerveMap_mapLax_comp_π α _, fun s => ?_⟩,
    fun s t f T hT => preservesFilteredColimits_of_isAssociatedFunctor hG f T hT⟩
  · obtain ⟨x, y, v, rfl⟩ := ComposableArrows.mk₁_surjective e
    rw [nerveMap_app_mk₁]
    refine (isCoCartesianEdge_iff G _).2 ?_
    exact (hα v.1 x.val).trans (congrArg (α y.base) ((isCoCartesianEdge_iff F v).1 he))
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective s
    exact isIndCompletion_fibreMap α _ b (hI b)

/-- Example: the constant family over `0 < 1` at the inclusion of the natural numbers in the
extended natural numbers. -/
theorem isFibrewiseIndCompletion_constant :
    IsFibrewiseIndCompletion.{w} (nerveMap (π (diagram (OrderHom.id : ℕ →o ℕ))))
      (nerveMap (π (diagram (OrderHom.id : ℕ∞ →o ℕ∞))))
      (nerveMap (mapLax (fun _ => natHom) fun f x =>
        (strict (k := OrderHom.id) OrderHom.id natHom (fun _ => rfl) f x).le)) :=
  isFibrewiseIndCompletion_of_natural (F := diagram (OrderHom.id : ℕ →o ℕ))
    (G := diagram (OrderHom.id : ℕ∞ →o ℕ∞)) (fun _ => natHom)
    (fun f x => strict (k := OrderHom.id) OrderHom.id natHom (fun _ => rfl) f x)
    (fun _ => isIndCompletion_nat) fun {i j} f => by
      have e : ((diagram (OrderHom.id : ℕ∞ →o ℕ∞)).map f).hom = OrderHom.id := by
        change step OrderHom.id i j = _
        unfold step
        split_ifs <;> rfl
      rw [show nerveMap ((diagram (OrderHom.id : ℕ∞ →o ℕ∞)).map f).hom.monotone.functor =
        𝟙 (nerve ℕ∞) from NerveCompact.nerveMap_eq_id _ (fun x => DFunLike.congr_fun e x)]
      exact FilteredExtensionSanity.preservesFilteredColimits_id _

/-- Non-example: each fibre is an Ind-completion and coCartesian edges are preserved, but the
transition `jump` does not preserve the colimit `⊤` of the chain of all natural numbers. -/
theorem not_isFibrewiseIndCompletion_jump :
    ¬ IsFibrewiseIndCompletion.{w} (nerveMap (π (diagram zeroNat))) (nerveMap (π (diagram jump)))
      (nerveMap (mapLax (fun _ => natHom) fun f x =>
        (strict zeroNat natHom jump_natHom f x).le)) := by
  rintro ⟨-, -, -, -, htr⟩
  have h := (preservesFilteredColimits_pushMap_iff (G := diagram jump)
    (homOfLE (Fin.zero_le 1))).1 (htr _ _ _ _ (isAssociatedFunctor_pushMap _ _))
  let p := nerveMap natEmbedding.monotone.functor
  have hl : IsLUB (Set.range fun k : (nerve ℕ) _⦋0⦌ => nerveEquiv (p.app _ k)) (⊤ : ℕ∞) :=
    ⟨fun _ _ => le_top, fun b hb =>
      le_of_eq (ENat.eq_top_iff_forall_ge.2 fun n => hb ⟨nerveEquiv.symm n, rfl⟩).symm⟩
  obtain ⟨c, hc⟩ := (NerveColimit.exists_isColimitCocone_iff p).2 ⟨⊤, hl⟩
  have htop : nerveEquiv (coconeApex c) = ⊤ :=
    ((NerveLimit.isColimitCocone_iff_isLUB p c).1 hc).unique hl
  have hm := (mapsToColimit_nerve_iff_isLUB _ p c).1
    (h (nerve ℕ) (fun n => small_nerve_obj.{w} ℕ n) p c NerveCompact.isCardinalFiltered_nerve_nat hc)
  have h1 : jump (nerveEquiv (coconeApex c)) ≤ 0 := hm.2 (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective k
    exact le_of_eq (jump_natHom n))
  rw [htop] at h1
  have h2 : (if (⊤ : ℕ∞) = ⊤ then (1 : ℕ∞) else 0) ≤ 0 := h1
  rw [if_pos rfl] at h2
  exact absurd h2 (not_le.2 zero_lt_one)

/-- Non-example: the family commutes only up to order, so the coCartesian edge from `1` over `0`
to `1` over `1` goes to an edge that is not coCartesian. -/
theorem not_isFibrewiseIndCompletion_lax :
    ¬ IsFibrewiseIndCompletion.{w} (nerveMap (π (diagram (OrderHom.id : ℕ →o ℕ))))
      (nerveMap (π (diagram zeroENat)))
      (nerveMap (mapLax (fun _ => natHom) fun f x =>
        TwoTermDiagram.lax (k := zeroENat) OrderHom.id natHom (fun _ => bot_le) f x)) := by
  rintro ⟨-, -, hco, -, -⟩
  let F := diagram (OrderHom.id : ℕ →o ℕ)
  let x : OrderedElements F := ⟨0, (1 : ℕ)⟩
  let y : OrderedElements F := ⟨1, (1 : ℕ)⟩
  let v : x ⟶ y := ⟨homOfLE (Fin.zero_le 1), le_refl (1 : ℕ)⟩
  have hi := hco _ ((isCoCartesianEdge_iff F v).2 rfl)
  rw [nerveMap_app_mk₁] at hi
  have he : (0 : ℕ∞) = ((1 : ℕ) : ℕ∞) := (isCoCartesianEdge_iff (diagram zeroENat) _).1 hi
  simp at he

/-- Non-example: the identity of the constant family at the natural numbers is not an
Ind-completion on the fibres. -/
theorem not_isFibrewiseIndCompletion_id :
    ¬ IsFibrewiseIndCompletion.{w} (nerveMap (π (diagram (OrderHom.id : ℕ →o ℕ))))
      (nerveMap (π (diagram (OrderHom.id : ℕ →o ℕ)))) (𝟙 _) := by
  rintro ⟨-, -, -, ⟨h, hI⟩, -⟩
  let F := diagram (OrderHom.id : ℕ →o ℕ)
  obtain ⟨_, _, hcol, -, -, -⟩ := hI (nerveEquiv.symm (0 : Fin 2))
  let e := fibreValIso F 0 ≪≫ fibreIso F 0
  obtain ⟨c, hc⟩ := hcol (nerve ℕ) (fun n => small_nerve_obj.{w} ℕ n) e.hom
    NerveCompact.isCardinalFiltered_nerve_nat
  obtain ⟨b, hb⟩ := (NerveColimit.exists_isColimitCocone_iff (e.hom ≫ e.inv)).1
    ⟨_, (isHomInitial_iff_of_iso (CategoryTheory.asIso (coconeSpaceMap e.inv e.hom)) c).2 hc⟩
  rw [e.hom_inv_id] at hb
  let m : ℕ := b
  have hh : m + 1 ≤ m := hb.1 ⟨nerveEquiv.symm (m + 1), rfl⟩
  omega

end InfinityCat.FibrewiseIndCompletionSanity
