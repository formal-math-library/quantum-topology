import Canon.Bridge.Proofs.InfinityCat.SliceTrivialFibration
import Canon.Bridge.Proofs.InfinityCat.TrivialFibrationColimits
import Canon.Lemmas.InfinityCat.Collage.Basic
import Canon.Lemmas.InfinityCat.CoherentHorn
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration

/-!
# Coherent cones with coefficients in a simplicial presheaf

For a simplicial presheaf `M` on a category `E` the cone space of `M` is the simplicial subset of
the slice over the tip of the coherent nerve of the collage spanned by the objects of `E`: its
`n`-simplices are chains `e₀ → ⋯ → eₙ` with coherently compatible simplices of the `M eᵢ`.  It is
functorial in the pair of the category and the presheaf, and a map of presheaves that is a trivial
fibration at every object gives a trivial fibration of cone spaces.

## Main definitions and results

* `CoherentNerve.Collage.coneSpace M`, `CoherentNerve.Collage.coneMap T α`.
* `CoherentNerve.Collage.rlp_monomorphisms_coneMap`.
-/

universe v u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory MorphismProperty SSet

namespace CoherentNerve.Collage

variable {E E' : Type u} [Category.{v} E] [Category.{v} E']
  {M : Eᵒᵖ ⥤ SSet.{v}} {M' : E'ᵒᵖ ⥤ SSet.{v}}

/-- A simplex constant at a map between objects of the category is that map. -/
theorem constSimplex_base {a b : E} (f : a ⟶ b) (d : SimplexCategoryᵒᵖ) :
    constSimplex (show (base a : Collage M) ⟶ base b from f) d = f :=
  congrArg ((homObj M (base a) (base b)).map (d.unop.const ⦋0⦌ 0).op)
    ((SSet.unitHomEquiv (homObj M (base a) (base b))).apply_symm_apply f)

variable (M) in
/-- The category as a part of the collage. -/
def baseFunctor : E ⥤ Collage M where
  obj := base
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable (T : E ⥤ E') (α : M ⟶ T.op ⋙ M')

/-- The simplicial functor of collages given by a functor and a map of presheaves over it. -/
noncomputable def mapFunctor : EnrichedFunctor SSet.{v} (Collage M) (Collage M') :=
  desc (T ⋙ baseFunctor M') tip (fun a => α.app (op a)) (by
    intro a b f d m
    have h := congrArg (fun g : M.obj (op b) ⟶ M'.obj (op (T.obj a)) => g.app d m)
      (α.naturality f.op)
    refine h.trans ?_
    exact (congrArg (fun g : T.obj a ⟶ T.obj b => (M'.map g.op).app d ((α.app (op b)).app d m))
      (constSimplex_base (M := M') (T.map f) d)).symm)

variable (M) in
/-- The tip, as a vertex of the coherent nerve of the collage. -/
noncomputable def tipVertex : (SimplicialNerve (Collage M)) _⦋0⦌ :=
  (ofNerve (Collage M)).app (op ⦋0⦌) (nerveEquiv.symm tip)

/-- The object is an object of the category. -/
def IsBase (X : Collage M) : Prop :=
  match X with
  | base _ => True
  | tip => False

theorem isBase_mapFunctor (X : Collage M) : IsBase ((mapFunctor T α).obj X) ↔ IsBase X :=
  match X with
  | base _ => Iff.rfl
  | tip => Iff.rfl

/-- An object of a collage in the collage of another presheaf on the same category. -/
def recast {N : Eᵒᵖ ⥤ SSet.{v}} (X : Collage M) : Collage N :=
  match X with
  | base a => base a
  | tip => tip

theorem isBase_recast {N : Eᵒᵖ ⥤ SSet.{v}} (X : Collage M) :
    IsBase (recast (N := N) X) ↔ IsBase X :=
  match X with
  | base _ => Iff.rfl
  | tip => Iff.rfl

variable (M) in
/-- The cone space: the simplices of the slice over the tip all of whose other vertices are
objects of the category. -/
noncomputable def coneSpace : (SSet.overVertex (tipVertex M)).Subcomplex where
  obj d := {σ | ∀ i : Fin (d.unop.len + 1),
    IsBase ((show EnrichedFunctor SSet.{v} (SimplicialThickening
      (ULift.{v} (Fin (d.unop.len + 1 + 1)))) (Collage M) from σ.1).obj ⟨ULift.up i.castSucc⟩)}
  map {d d'} g σ hσ i := by
    have h := hσ (g.unop.toOrderHom i)
    rw [← SSet.overVertex.extendLast_castSucc g.unop i] at h
    exact h

/-- The last vertex of a simplex of the slice over the tip is the tip. -/
theorem tip_of_vertex {d : SimplexCategoryᵒᵖ} (σ : (SSet.overVertex (tipVertex M)).obj d) :
    (show EnrichedFunctor SSet.{v} (SimplicialThickening
      (ULift.{v} (Fin (d.unop.len + 1 + 1)))) (Collage M) from σ.1).obj
        ⟨ULift.up (Fin.last _)⟩ = tip :=
  congrArg (fun S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1)))
    (Collage M) => S.obj ⟨ULift.up 0⟩) σ.2

/-- The vertices of a cone other than the last are the objects of the category. -/
theorem isBase_iff_ne_last {d : SimplexCategoryᵒᵖ}
    (σ : (coneSpace M : SSet.{max u v}).obj d) (k : ULift.{v} (Fin (d.unop.len + 1 + 1))) :
    IsBase ((show EnrichedFunctor SSet.{v} (SimplicialThickening
      (ULift.{v} (Fin (d.unop.len + 1 + 1)))) (Collage M) from σ.1.1).obj ⟨k⟩) ↔
        k.down ≠ Fin.last (d.unop.len + 1) := by
  refine ⟨fun hk h => ?_, fun h => ?_⟩
  · obtain rfl : k = ULift.up (Fin.last _) := ULift.ext _ _ h
    rw [tip_of_vertex σ.1] at hk
    exact hk
  · obtain ⟨k₀, hk₀⟩ := Fin.exists_castSucc_eq.2 h
    obtain rfl : k = ULift.up k₀.castSucc := ULift.ext _ _ hk₀.symm
    exact σ.2 k₀

theorem mapOfEnriched_tipVertex :
    (mapOfEnriched (mapFunctor T α)).app _ (tipVertex M) = tipVertex M' :=
  eq_ofNerve_zero ((mapOfEnriched (mapFunctor T α)).app _ (tipVertex M))

/-- The map of slices over the tips. -/
noncomputable def sliceMap : SSet.overVertex (tipVertex M) ⟶ SSet.overVertex (tipVertex M') :=
  SSet.overVertex.mapTo (mapOfEnriched (mapFunctor T α)) (tipVertex M) ≫
    eqToHom (congrArg SSet.overVertex (mapOfEnriched_tipVertex T α))

theorem sliceMap_val {d : SimplexCategoryᵒᵖ} (σ : (SSet.overVertex (tipVertex M)).obj d) :
    ((sliceMap T α).app d σ).1 = (mapOfEnriched (mapFunctor T α)).app _ σ.1 := by
  have key : ∀ {y z : (SimplicialNerve (Collage M')) _⦋0⦌} (e : y = z)
      (τ : (SSet.overVertex y).obj d),
      ((eqToHom (congrArg SSet.overVertex e)).app d τ).1 = τ.1 := by
    rintro y z rfl τ
    rfl
  exact key (mapOfEnriched_tipVertex T α) _

theorem mem_coneSpace_sliceMap {d : SimplexCategoryᵒᵖ}
    (σ : (SSet.overVertex (tipVertex M)).obj d) :
    (sliceMap T α).app d σ ∈ (coneSpace M').obj d ↔ σ ∈ (coneSpace M).obj d := by
  refine forall_congr' fun i => ?_
  rw [sliceMap_val]
  exact isBase_mapFunctor T α _

theorem preimage_coneSpace : (coneSpace M').preimage (sliceMap T α) = coneSpace M :=
  Subfunctor.ext (funext fun _ => Set.ext fun σ => mem_coneSpace_sliceMap T α σ)

/-- The map of cone spaces given by a functor and a map of presheaves over it. -/
noncomputable def coneMap : (coneSpace M : SSet.{max u v}) ⟶ coneSpace M' :=
  SSet.Subcomplex.lift ((coneSpace M).ι ≫ sliceMap T α) (by
    rintro d _ ⟨σ, rfl⟩
    exact (mem_coneSpace_sliceMap T α σ.1).2 σ.2)

theorem coneMap_val {d : SimplexCategoryᵒᵖ} (σ : (coneSpace M : SSet.{max u v}).obj d) :
    ((coneMap T α).app d σ).1.1 = (mapOfEnriched (mapFunctor T α)).app _ σ.1.1 :=
  sliceMap_val T α σ.1

/-- Simplicial functors of collages compose, on each simplex. -/
theorem sigma_mapFunctor_comp {E'' : Type u} [Category.{v} E''] {M'' : E''ᵒᵖ ⥤ SSet.{v}}
    (T' : E' ⥤ E'') (α' : M' ⟶ T'.op ⋙ M'') (U : E ⥤ E'') (hU : T ⋙ T' = U)
    (β : M ⟶ U.op ⋙ M'')
    (hβ : ∀ a, HEq (α.app (op a) ≫ α'.app (op (T.obj a))) (β.app (op a))) {X Y : Collage M}
    {e : SimplexCategoryᵒᵖ} (f : (homObj M X Y).obj e) :
    (⟨_, _, ((mapFunctor T' α').map _ _).app e (((mapFunctor T α).map X Y).app e f)⟩ :
        Σ P Q : Collage M'', (sHom P Q).obj e) =
      ⟨_, _, ((mapFunctor U β).map X Y).app e f⟩ := by
  subst hU
  rcases X with a | _ <;> rcases Y with b | _
  · exact congrArg (fun g => (⟨base (T'.obj (T.obj a)), base (T'.obj (T.obj b)), g⟩ :
      Σ P Q : Collage M'', (sHom P Q).obj e))
        (((congrArg (((mapFunctor T' α').map (base (T.obj a)) (base (T.obj b))).app e)
          (constSimplex_base (T.map f) e)).trans (constSimplex_base (T'.map (T.map f)) e)).trans
            (constSimplex_base ((T ⋙ T').map f) e).symm)
  · exact congrArg (fun g => (⟨base (T'.obj (T.obj a)), tip, g⟩ :
      Σ P Q : Collage M'', (sHom P Q).obj e))
        (congrArg (fun g : M.obj (op a) ⟶ M''.obj (op (T'.obj (T.obj a))) => g.app e f)
          (eq_of_heq (hβ a)))
  · exact PEmpty.elim f
  · rfl

/-- Maps of cone spaces compose. -/
theorem coneMap_comp {E'' : Type u} [Category.{v} E''] {M'' : E''ᵒᵖ ⥤ SSet.{v}} (T' : E' ⥤ E'')
    (α' : M' ⟶ T'.op ⋙ M'') (U : E ⥤ E'') (hU : T ⋙ T' = U) (β : M ⟶ U.op ⋙ M'')
    (hβ : ∀ a, HEq (α.app (op a) ≫ α'.app (op (T.obj a))) (β.app (op a))) :
    coneMap T α ≫ coneMap T' α' = coneMap U β := by
  ext d σ
  refine Subtype.ext (Subtype.ext ?_)
  refine (coneMap_val T' α' ((coneMap T α).app d σ)).trans
    (Eq.trans ?_ (coneMap_val U β σ).symm)
  refine (congrArg ((mapOfEnriched (mapFunctor T' α')).app _) (coneMap_val T α σ)).trans ?_
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))))
    (Collage M) := σ.1.1
  show (S.comp SSet (mapFunctor T α)).comp SSet (mapFunctor T' α') =
    S.comp SSet (mapFunctor U β)
  exact enrichedFunctor_ext_of_sigma fun i j e w =>
    sigma_mapFunctor_comp T α T' α' U hU β hβ ((S.map i j).app e w)

/-- A functor bijective on objects and fully faithful with a map of presheaves that is a trivial
fibration at each object gives a trivial fibration of coherent nerves of collages. -/
theorem rlp_monomorphisms_mapOfEnriched_mapFunctor (hT : Function.Surjective T.obj)
    (hT' : T.FullyFaithful) (hα : ∀ a : Eᵒᵖ, (monomorphisms SSet.{v}).rlp (α.app a)) :
    (monomorphisms SSet.{max u v}).rlp (mapOfEnriched (mapFunctor T α)) := by
  have hiso : ∀ {A B : SSet.{v}} (g : A ⟶ B), (∀ d, Function.Bijective (g.app d)) →
      (monomorphisms SSet.{v}).rlp g := fun g hg => by
    have : IsIso g := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      exact hg d
    exact MorphismProperty.rlp_of_isIso _ g
  refine rlp_monomorphisms_mapOfEnriched _ ?_ ?_
  · rintro (e | _)
    · obtain ⟨a, rfl⟩ := hT e
      exact ⟨base a, rfl⟩
    · exact ⟨tip, rfl⟩
  · rintro (a | _) (b | _)
    · refine hiso _ fun d => ?_
      have h : ∀ f : a ⟶ b,
          ((mapFunctor T α).map (base a) (base b)).app d f = T.map f := fun f =>
        constSimplex_base (T.map f) d
      refine ⟨fun f g e => hT'.map_injective ((h f).symm.trans (e.trans (h g))), fun g => ?_⟩
      exact ⟨hT'.preimage g, (h _).trans (hT'.map_preimage g)⟩
    · exact hα (op a)
    · exact hiso _ fun _ => ⟨fun x => PEmpty.elim x, fun x => PEmpty.elim x⟩
    · exact hiso _ fun _ => ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩

/-- The map of cone spaces of a fully faithful functor surjective on objects and a map of
presheaves that is a trivial fibration at each object is a trivial fibration. -/
theorem rlp_monomorphisms_coneMap (hT : Function.Surjective T.obj)
    (hT' : T.FullyFaithful) (hα : ∀ a : Eᵒᵖ, (monomorphisms SSet.{v}).rlp (α.app a)) :
    (monomorphisms SSet.{max u v}).rlp (coneMap T α) := by
  have hN : trivialFibrations (mapOfEnriched (mapFunctor T α)) :=
    rlp_monomorphisms_mapOfEnriched_mapFunctor T α hT hT' hα
  have hs : (monomorphisms SSet.{max u v}).rlp (sliceMap T α) :=
    (monomorphisms SSet.{max u v}).rlp.comp_mem _ _
      (SSet.trivialFibrations_mapTo (SSet.isRightFibration_of_trivialFibrations hN) (tipVertex M))
      (MorphismProperty.rlp_of_isIso _ _)
  intro K L i hi
  constructor
  intro k l sq
  have := hs i hi
  have sq' : CommSq (k ≫ (coneSpace M).ι) i (sliceMap T α) (l ≫ (coneSpace M').ι) := ⟨by
    have h := sq.w =≫ (coneSpace M').ι
    exact h.trans (Category.assoc _ _ _)⟩
  refine ⟨⟨{ l := SSet.Subcomplex.lift sq'.lift ?_, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rintro d _ ⟨z, rfl⟩
    refine (mem_coneSpace_sliceMap T α _).1 ?_
    have h := congrArg (fun g => g.app d z) sq'.fac_right
    exact (congrArg (· ∈ (coneSpace M').obj d) h).mpr (l.app d z).2
  · rw [← cancel_mono (coneSpace M).ι, Category.assoc]
    exact sq'.fac_left
  · rw [← cancel_mono (coneSpace M').ι, Category.assoc]
    exact sq'.fac_right

end CoherentNerve.Collage
