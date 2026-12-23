/-
The final datum on the lettered families over the letters.
-/
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.CartesianFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.FibrewiseFinal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallExtension

/-!
# Final maps on the fibres of the lettered families

A final inert-preserving map on small families that is `b` at the module colour gives on the
lettered families over each set of letters a final member among the inert-preserving maps that
are `b` at the module colour, and these classes are kept by pushing along cartesian morphisms
(Lurie, *Higher algebra*, 4.7.1.34).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isFinalDatum`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat MonoidalClosed ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The lettered families with one point, a module colour. -/
abbrev IsModuleLettered : Unit → LetteredFamily.{u} → Prop :=
  fun _ x => x.family = moduleColour

/-- The indices of lettered families. -/
abbrev letteredIndex : LetteredFamily.{u} ⥤ FinPtd.{u} :=
  LetteredFamily.toFamily ⋙ splitInclusion ⋙ ModuleFamily.indexFunctor

/-- The module colour has one endomorphism. -/
theorem hom_moduleColour_eq (f : moduleColour.{u} ⟶ moduleColour) : f = 𝟙 _ := by
  refine SplitFamily.hom_ext' (leftModuleOperad.Pair.Hom.ext ?_ ?_) <;> funext (i : Fin 1)
  · obtain ⟨l, s, e, -, hl⟩ := f.hom.1.1.exists_fibre_eq (j := i) (Set.mem_univ _)
    obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => hl a ha (Set.mem_univ _)
    obtain rfl : s = i := Subsingleton.elim (α := Fin 1) _ _
    exact (f.hom.1.1.mem_fibre s s).1 (e ▸ List.mem_singleton_self s)
  · obtain ⟨l, s, e, -, hl⟩ := f.hom.1.1.exists_fibre_eq (j := i) (Set.mem_univ _)
    obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => hl a ha (Set.mem_univ _)
    exact e.trans (congrArg (fun a => [a]) (Subsingleton.elim (α := Fin 1) s i))

/-- A morphism of families that are the module colour is the identification. -/
theorem eq_eqToHom_of_moduleColour {X Y : SplitFamily.{u}} (hX : X = moduleColour)
    (hY : Y = moduleColour) (f : X ⟶ Y) : f = eqToHom (hX.trans hY.symm) := by
  subst hX hY
  exact hom_moduleColour_eq f

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {b : V _⦋0⦌}

/-- The value of a pointed action at the module colour. -/
theorem smallMap_smallModule (z : (smallSections q b : SSet.{u}) _⦋0⦌) :
    (smallMap z).app (op ⦋0⦌) (nerveEquiv.symm smallModule.{u}) = b := by
  have hid : ∀ {W : SSet.{u}} (w : W _⦋0⦌) (r : ⦋0⦌ ⟶ ⦋0⦌), W.map r.op w = w := fun w r => by
    rw [Subsingleton.elim r (𝟙 _), op_id, Functor.map_id_apply]
  let pz : ((Δ[0] : SSet.{u}) ⊗ (smallSections q b : SSet.{u}) : SSet.{u}) _⦋0⦌ :=
    (SSet.yonedaEquiv (𝟙 _), z)
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) pz)
    (whiskerRight_uncurry_relativeSections (q := q) (v := smallEnvelope)
      (P := IsSmallInert q) (m := SSet.const (nerveEquiv.symm smallModule.{u}))
      (B := SSet.const b))
  refine Eq.trans ?_ (h.trans (hid b _))
  refine congrArg ((uncurry (smallSections q b).ι).app (op ⦋0⦌)) ?_
  exact Prod.ext
    (hid (W := nerve SmallFamily.{u}) (nerveEquiv.symm smallModule.{u})
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).symm
    (hid (W := (smallSections q b : SSet.{u})) z (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))

/-- The value at the module colour lies over the indices. -/
theorem const_comp_eq_letteredIndex (hb : q.app _ b = NFin.pt 1) :
    (SSet.const b : (chainsInSome IsModuleLettered.{u} : SSet.{u}) ⟶ V) ≫ q =
      (chainsInSome IsModuleLettered).ι ≫ nerveMap letteredIndex := by
  ext d ⟨x, hx⟩
  let c : ComposableArrows LetteredFamily.{u} d.unop.len := x
  have hc : c ⋙ LetteredFamily.toFamily = (Functor.const _).obj moduleColour :=
    CategoryTheory.Functor.ext (fun i => hx.choose_spec i) fun i j f =>
      (eq_eqToHom_of_moduleColour (hx.choose_spec i) (hx.choose_spec j) _).trans
        ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm
  refine (NatTrans.naturality_apply q (SimplexCategory.const d.unop ⦋0⦌ 0).op b).trans ?_
  refine (congrArg (fun p => NFin.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op p) hb).trans ?_
  exact (congrArg (fun F : Fin (d.unop.len + 1) ⥤ SplitFamily.{u} =>
    F ⋙ splitInclusion ⋙ ModuleFamily.indexFunctor) hc).symm

namespace LetterFibre

variable {S : Letters.{u}}

/-- The chains of module colours in a fibre are constant. -/
theorem eq_const_of_family_eq {d : SimplexCategoryᵒᵖ} (x : (nerve (LetterFibre S)).obj d)
    (hx : ∀ i, ((x : ComposableArrows (LetterFibre S) d.unop.len).obj i).1.family =
      moduleColour) :
    x = (nerve (LetterFibre S)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (nerveEquiv.symm (moduleFibre S).obj) := by
  let c : ComposableArrows (LetterFibre S) d.unop.len := x
  have hone : ∀ i, memberCount (c.obj i) ≤ 1 := fun i => by
    rw [show memberCount (c.obj i) = moduleColour.{u}.obj.card from
      congrArg (fun X : SplitFamily.{u} => X.obj.card) (hx i)]
    exact le_rfl
  let c' : (nerve (Stage S 0)).obj d :=
    ObjectProperty.lift (InStage S 0) c fun i => Or.inl (isSmallFibre_of_le_one (hone i))
  have hc' : ∀ i, (c' : ComposableArrows (Stage S 0) d.unop.len).obj i = moduleFibre S :=
    fun i => by
    have hpts : ∀ X : SplitFamily.{u}, X = moduleColour → ∃ p : SplitFamily.Points X,
        (∀ j, j = p) ∧ p ∈ X.obj.points.2 := by
      rintro X rfl
      exact ⟨(0 : Fin 1), fun j => Subsingleton.elim (α := Fin 1) _ _, Set.mem_univ _⟩
    obtain ⟨p, hp, hp'⟩ := hpts _ (hx i)
    exact eq_moduleFibre p hp ((letterOf_eq_none_iff _ p).2 hp')
  refine Eq.trans (congrArg ((nerveMap (ObjectProperty.ι (InStage S 0))).app d)
    (eq_const_of_forall_obj c' hc')) ?_
  refine (NatTrans.naturality_apply _ _ _).trans ?_
  exact congrArg ((nerve (LetterFibre S)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
    (ComposableArrows.ext₀ rfl)

variable [IsSymmetricMonoidal q]

/-- The final pointed action on a fibre. -/
theorem exists_fibre_member (S : Letters.{u}) (z : (smallSections q b : SSet.{u}) _⦋0⦌) :
    ∃ t : nerve (LetterFibre S) ⟶ V, t ≫ q = nerveMap (fibreIndex S) ∧ KeepsInert q t ∧
      nerveMap (ObjectProperty.ι (InStage S 0)) ≫ t = nerveMap (toSmall S) ≫ smallMap z := by
  have hzc := relativeSections_vertex z
  let g : nerve (Stage S 0) ⊗ (Δ[0] : SSet.{u}) ⟶ V :=
    fst _ _ ≫ nerveMap (toSmall S) ≫ smallMap z
  obtain ⟨G, hGs, -, hGq, hGl⟩ := exists_fibre_extension (⊥ : (Δ[0] : SSet.{u}).Subcomplex) g
    (by rw [Category.assoc, Category.assoc, hzc.2]; rfl)
    (fun t a c f hf _ => by
      have h := hzc.1 (ComposableArrows.mk₁ ((toSmall S).map f))
        ((congrArg (IsCoCartesianEdge moduleEnvelope) ((congrArg ((nerveMap splitInclusion).app _)
          (nerveMap_app_mk₁ isSmall.ι ((toSmall S).map f))).trans (nerveMap_app_mk₁ _ _))).mpr
          ((isInertHom_iff _).1 hf))
      exact (congrArg (fun e => IsCoCartesianEdge q ((smallMap z).app _ e))
        (nerveMap_app_mk₁ (toSmall S) f)).mpr h)
    { app := fun d => ↾fun y => y.2.2.elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun y => y.2.2.elim }
    (by ext d y; exact y.2.2.elim) (fun t => t.2.elim) (by ext d y; exact y.2.2.elim)
  let k : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  refine ⟨lift (𝟙 _) (SSet.const k) ≫ G, ?_, hGl k, ?_⟩
  · ext d x
    exact congrArg (fun φ => φ.app d (x, (SSet.const k : nerve (LetterFibre S) ⟶ _).app d x)) hGq
  · refine Eq.trans ?_ (congrArg (lift (𝟙 _) (SSet.const k) ≫ ·) hGs |>.trans ?_)
    · ext d x
      rfl
    · exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)

end LetterFibre

open LetterFibre

attribute [local instance] uliftCategory

/-- **The final datum.**  With a final pointed action, the inert-preserving maps that are `b` at
the module colour on the fibres of the lettered families have final members, that are the pointed
action on the small families. -/
theorem exists_isFinalDatum [IsSymmetricMonoidal q] (hb : q.app _ b = NFin.pt 1)
    {z : (smallSections q b : SSet.{u}) _⦋0⦌} (hz : IsStronglyFinal z) :
    ∃ t : ∀ S : Letters.{u}, nerve (LetterFibre S) ⟶ V,
      IsFinalDatum q LetteredFamily.toLetters letteredIndex IsModuleLettered (SSet.const b)
        (fun _ => KeepsInert q) t ∧
      ∀ S, nerveMap (ObjectProperty.ι (InStage S 0)) ≫ t S =
        nerveMap (toSmall S) ≫ smallMap z := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  choose t htq htl hts using fun S => exists_fibre_member S z
  have htb : ∀ S d, (t S).app d ((nerve (LetterFibre S)).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (nerveEquiv.symm (moduleFibre S).obj)) =
        V.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b := fun S d => by
    refine (NatTrans.naturality_apply (t S) _ _).trans
      (congrArg (V.map (SimplexCategory.const d.unop ⦋0⦌ 0).op) ?_)
    refine Eq.trans ?_ ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (moduleFibre S)))
      (hts S)).trans ((congrArg ((smallMap z).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl)).trans (smallMap_smallModule z)))
    exact congrArg ((t S).app _) (ComposableArrows.ext₀ rfl)
  refine ⟨t, ?_, hts⟩
  refine
    { fA_comp := const_comp_eq_letteredIndex hb
      mem_of_cartesian := fun _ {x x'} φ {R S} f _ h =>
        LetteredFamily.family_eq_moduleColour_of_isStronglyCartesian φ f h
      isCoCartesianEdge := fun _ {x x'} φ {R S} f _ hx hx' => by
        refine cast (congrArg (IsCoCartesianEdge q) ?_) (isCoCartesianEdge_σ (p := q) hq.1 b)
        exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => V.map r.op b) (Subsingleton.elim _ _)
      t_comp := htq
      t_eq := fun S d x hx => ?_
      t_mem := htl
      push := ?_
      final := ?_ }
  · have e := eq_const_of_family_eq x fun i => hx.choose_spec i
    exact ((congrArg ((t S).app d) e).trans (htb S d)).symm
  · intro S S' c g ω hω G _ hG L _ hL₀ hLc a a' f hf
    refine isCoCartesianEdge_app_end hq.1 L _ ?_ hLc
    rw [hL₀]
    refine (congrArg (fun e => IsCoCartesianEdge q (G.app _ e)) (nerveMap_app_mk₁ c f)).mpr
      (hG _ ?_)
    exact @isInertHom_of_cartesian_square S S' (c.obj a) (c.obj a') a a' g (ω.app a) (ω.app a')
      (hω a) (hω a') (c.map f) f (ω.naturality f) hf
  intro S T _ κ K G hGq hA hcov hC hlast
  let K' : κ → ULift.{u} T → Prop := fun a s => K a s.down
  let K₀ : (nerve (ULift.{u} T)).Subcomplex := chainsInSome K'
  let toProd : nerve (LetterFibre S) ⊗ nerve (ULift.{u} T) ⟶ nerve (LetterFibre S × T) :=
    { app := fun d => ↾fun y => Functor.prod'
        (y.1 : ComposableArrows (LetterFibre S) d.unop.len)
        ((y.2 : ComposableArrows (ULift.{u} T) d.unop.len) ⋙ ULift.downFunctor)
      naturality := fun _ _ _ => rfl }
  let fromProd : nerve (LetterFibre S × T) ⟶ nerve (LetterFibre S) ⊗ nerve (ULift.{u} T) :=
    lift (nerveMap (CategoryTheory.Prod.fst _ _))
      (nerveMap (CategoryTheory.Prod.snd _ _ ⋙ ULift.upFunctor))
  let U := chainsInSome (timeClasses K (fibreClasses LetteredFamily.toLetters IsModuleLettered S))
  let G₀ : nerve (LetterFibre S) ⊗ (K₀ : SSet.{u}) ⟶ V :=
    Subcomplex.lift (B := U) (nerve (LetterFibre S) ◁ K₀.ι ≫ toProd) (by
      rintro d _ ⟨⟨x, ⟨y, a, hy⟩⟩, rfl⟩
      exact ⟨.inl a, hy⟩) ≫ G
  have hK₀ : ∀ s : (nerve (ULift.{u} T)) _⦋0⦌, s ∈ K₀.obj (op ⦋0⦌) := fun s => by
    obtain ⟨a, ha⟩ := hcov ((s : ComposableArrows (ULift.{u} T) 0).obj 0).down
    exact ⟨a, fun (i : Fin 1) => by rw [Subsingleton.elim i 0]; exact ha⟩
  have hslice : ∀ (s : (K₀ : SSet.{u}) _⦋0⦌) {a} (h : K a
      ((s.1 : ComposableArrows (ULift.{u} T) 0).obj 0).down),
      lift (𝟙 _) (SSet.const s) ≫ G₀ =
        timeSlice (fibreClasses LetteredFamily.toLetters IsModuleLettered S) h ≫ G := by
    rintro ⟨v, hv⟩ a h
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective v
    ext d x
    exact congrArg (G.app d) (Subtype.ext rfl)
  have hG₀b : lift (SSet.const (nerveEquiv.symm (moduleFibre S).obj)) (𝟙 (K₀ : SSet.{u})) ≫ G₀ =
      SSet.const b := by
    ext d y
    refine Eq.trans (congrArg (G.app d) (Subtype.ext rfl)) ((hA d _ () fun i => ?_).trans rfl)
    rfl
  obtain ⟨G', hG'q, hG'₀, -, hG'b⟩ := exists_final_fibre_extension (S := S) (K₀ := K₀)
    (G₀ := G₀) hb hK₀ hz
    (by
      ext d y
      exact congrArg (fun φ => φ.app d
        ⟨toProd.app d (y.1, y.2.1), y.2.2.elim fun a ha => ⟨.inl a, ha⟩⟩) hGq)
    (fun s => by
      obtain ⟨a, ha⟩ := s.2
      rw [hslice s (ha 0)]
      exact hC (ha 0))
    hG₀b
    (fun n k _ hk => by
      obtain ⟨a, ha⟩ := hK₀ ((nerve (ULift.{u} T)).map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op k)
      rw [hslice ⟨_, a, ha⟩ (ha 0)]
      refine Eq.trans ?_ (hts S)
      refine congrArg (nerveMap (ObjectProperty.ι (InStage S 0)) ≫ ·) ?_
      exact hlast ((k : ComposableArrows (ULift.{u} T) (n + 1)) ⋙ ULift.downFunctor)
        (fun a' => by
          by_contra h
          push Not at h
          exact hk ⟨a', h⟩) (ha 0))
  refine ⟨fromProd ≫ G', ?_, by
    ext d x
    exact congrArg (fun φ => φ.app d (fromProd.app d x)) hG'q⟩
  ext d ⟨x, hx⟩
  obtain ⟨a | a, ha⟩ := hx
  · exact (congrArg (fun φ => φ.app d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x,
      ⟨(nerveMap (CategoryTheory.Prod.snd _ _ ⋙ ULift.upFunctor)).app d x, a, ha⟩)) hG'₀).trans
        rfl
  · have e := eq_const_of_family_eq ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x)
      fun i => ha i
    refine Eq.trans ?_ (hA d x a ha).symm
    refine Eq.trans ?_ (congrArg (fun φ => φ.app d
      ((nerveMap (CategoryTheory.Prod.snd _ _ ⋙ ULift.upFunctor)).app d x)) hG'b)
    exact congrArg (fun y => G'.app d (y,
      (nerveMap (CategoryTheory.Prod.snd _ _ ⋙ ULift.upFunctor)).app d x)) e

end FieldTheoryResults.DefectTriple

end
