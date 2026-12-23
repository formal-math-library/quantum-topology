import Canon.CobordismProgram.SpectrumStabilisation
import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages
import Canon.Lemmas.CobordismProgram.LoopLevelStages
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# The stabilisation is an Ω-spectrum of Kan complexes

The adjoint structure maps of the stabilisation of a spectrum of simplicial sets are
isomorphisms, and its levels are Kan complexes when those of the spectrum are.

## Main results

* `CobordismProgram.SimplicialStabilisation.isIso_adjointStructureMap`: the stabilisation is an
  Ω-spectrum.
* `CobordismProgram.SimplicialStabilisation.kanComplex`: Kan levels give Kan levels.
* `CobordismProgram.isOmegaSpectrum_simplicialStabilisation`: `LY` is an Ω-spectrum of Kan
  complexes.
* `CobordismProgram.SimplicialStabilisation.mono_unit_app`: injective adjoint structure maps give
  an injective unit.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

open SSet (loopLift loopEval loopLevel_hom_ext whiskerRight_loopLift_loopEval)

namespace SimplicialStabilisation

variable (X : SSet.Spectrum.{u})

/-- The adjoint structure map of the stabilised spectrum. -/
theorem adjointStructureMap_spectrum (m : ℕ) :
    (spectrum X).adjointStructureMap m = adjoint X m :=
  loopLevel_hom_ext (adjointStructureMap_eval (spectrum X) m)

/-- The adjoint structure maps are isomorphisms, by finiteness of the cylinder on a simplex. -/
theorem isIso_adjoint (m : ℕ) : IsIso (adjoint X m) := by
  suffices h : ∀ k : SimplexCategoryᵒᵖ, Function.Bijective ((adjoint X m).app k) by
    have : ∀ k, IsIso ((adjoint X m).app k) := fun k => (isIso_iff_bijective _).2 (h k)
    exact NatIso.isIso_of_isIso_app _
  intro k
  let yon {A : SSet.{u}} (a : A.obj k) : SSet.stdSimplex.obj k.unop ⟶ A :=
    (SSet.yonedaEquiv (n := k.unop)).symm a
  have nat : ∀ {A B : SSet.{u}} (f : A ⟶ B) (a : A.obj k), yon a ≫ f = yon (f.app k a) := by
    intro A B f a
    exact (SSet.yonedaEquiv_symm_comp _ _)
  refine ⟨fun x x' h => ?_, fun z => ?_⟩
  · obtain ⟨r, a, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (system X m))) x
    obtain ⟨r', a', rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (system X m))) x'
    let s := max r r'
    let b := (trans X m (le_max_left r r')).app k a
    let b' := (trans X m (le_max_right r r')).app k a'
    have hb : (incl X s m).app k b = (incl X r m).app k a :=
      congrArg (fun φ => φ.app k a) (trans_incl X m (le_max_left r r'))
    have hb' : (incl X s m).app k b' = (incl X r' m).app k a' :=
      congrArg (fun φ => φ.app k a') (trans_incl X m (le_max_right r r'))
    change (incl X r m).app k a = (incl X r' m).app k a'
    change (adjoint X m).app k ((incl X r m).app k a) =
      (adjoint X m).app k ((incl X r' m).app k a') at h
    rw [← hb, ← hb'] at h ⊢
    have e : (yon ((step X s m).1.app k b)) ≫ inclLoop X s m =
        (yon ((step X s m).1.app k b')) ≫ inclLoop X s m := by
      rw [nat, nat]
      refine congrArg yon ?_
      exact (congrArg (fun φ => φ.app k b) (incl_adjoint X s m)).symm.trans
        (h.trans (congrArg (fun φ => φ.app k b') (incl_adjoint X s m)))
    obtain ⟨t, p, hp⟩ := LoopLevel.exists_stage_eq (colimit.isColimit (system X (m + 1)))
      (fun n => (stage X n (m + 1)).2)
      (fun h => (congrArg (_ ≫ ·) (system_map_eq X _ h)).trans (base_trans X _ _))
      (base X (m + 1)) (fun n => base_incl X n (m + 1)) _ _ e
    let q : s + 1 ≤ t + 1 := Nat.succ_le_succ (leOfHom p)
    have hp' : (trans X m q).app k ((step X s m).1.app k b) =
        (trans X m q).app k ((step X s m).1.app k b') := by
      rw [← map_trans X m (leOfHom p)]
      have e' := hp
      rw [LoopLevel.map_congr (system_map_eq X _ p) _ (base_trans X _ _)] at e'
      exact (SSet.yonedaEquiv (n := k.unop)).symm.injective
        ((nat _ _).symm.trans (e'.trans (nat _ _)))
    have w : ∀ c : (stage X s m).1.obj k, (incl X s m).app k c = (incl X (t + 1) m).app k
        ((trans X m q).app k ((step X s m).1.app k c)) := fun c => by
      have h₁ : (incl X (s + 1) m).app k ((step X s m).1.app k c) = (incl X s m).app k c :=
        congrArg (fun φ => φ.app k c) (step_incl X s m)
      have h₂ : (incl X (t + 1) m).app k ((trans X m q).app k ((step X s m).1.app k c)) =
          (incl X (s + 1) m).app k ((step X s m).1.app k c) :=
        congrArg (fun φ => φ.app k ((step X s m).1.app k c)) (trans_incl X m q)
      exact h₁.symm.trans h₂.symm
    rw [w b, w b', hp']
  · obtain ⟨r, y, hy⟩ := LoopLevel.exists_stage (colimit.isColimit (system X (m + 1)))
      (fun n => (stage X n (m + 1)).2)
      (fun h => (congrArg (_ ≫ ·) (system_map_eq X _ h)).trans (base_trans X _ _))
      (base X (m + 1)) (fun n => base_incl X n (m + 1)) (yon z)
    refine ⟨(incl X (r + 1) m).app k (SSet.yonedaEquiv y), ?_⟩
    refine (congrArg (fun φ => φ.app k (SSet.yonedaEquiv y)) (incl_succ_adjoint X r m)).trans ?_
    exact (SSet.yonedaEquiv_comp y _).symm.trans
      ((congrArg SSet.yonedaEquiv hy).trans (Equiv.apply_symm_apply _ z))

/-- The stabilised spectrum has bijective adjoint structure maps. -/
theorem isIso_adjointStructureMap (m : ℕ) : IsIso ((spectrum X).adjointStructureMap m) :=
  adjointStructureMap_spectrum X m ▸ isIso_adjoint X m

/-- The stages of a spectrum with Kan levels are Kan complexes. -/
theorem kanComplex_stage (hX : ∀ n, SSet.KanComplex (X.X n)) :
    ∀ r m, SSet.KanComplex (stage X r m).1 := fun r m =>
  match r with
  | 0 => hX m
  | r + 1 =>
    have := kanComplex_stage hX r (m + 1)
    LoopLevel.kanComplex _

/-- The levels are Kan complexes. -/
theorem kanComplex (hX : ∀ n, SSet.KanComplex (X.X n)) (m : ℕ) :
    SSet.KanComplex ((spectrum X).X m) :=
  have (r : ℕ) : SSet.KanComplex ((system X m).obj r) := kanComplex_stage X hX r m
  SphereGamma.kanComplex_pt (colimit.isColimit (system X m))

/-- Homotopy classes of maps are kept by composition before them. -/
theorem eqvGen_homotopy_comp {A B K : SSet.{u}} (g : A ⟶ B) {a b : B ⟶ K}
    (h : Relation.EqvGen (fun a b : B ⟶ K => Nonempty (SSet.Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : A ⟶ K => Nonempty (SSet.Homotopy a b)) (g ≫ a) (g ≫ b) := by
  induction h with
  | rel a b hab =>
    exact .rel _ _ (hab.map fun H : SSet.Homotopy a b => (SSet.RelativeMorphism.Homotopy.precomp H
      (SSet.RelativeMorphism.botEquiv.symm g) (SSet.Subcomplex.isInitialBot.hom_ext _ _) :
        SSet.Homotopy (g ≫ a) (g ≫ b)))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The stabilisation of a spectrum with Kan levels is an Ω-spectrum: its levels are Kan complexes
and its adjoint structure maps are isomorphisms, hence weak equivalences. -/
theorem isOmegaSpectrum (hX : ∀ n, SSet.KanComplex (X.X n)) :
    SSet.Spectrum.IsOmegaSpectrum (spectrum X) := by
  refine fun m => ⟨kanComplex X hX m, fun K _ => ?_⟩
  have := isIso_adjointStructureMap X m
  refine ⟨fun g => ⟨inv ((spectrum X).adjointStructureMap m) ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact .refl _
  · have e := eqvGen_homotopy_comp (inv ((spectrum X).adjointStructureMap m)) hh
    rwa [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] at e

/-- The stabilisation of a spectrum with one simplex in every degree above its level `0` has at
most one simplex in every degree of every level. -/
theorem subsingleton_level {K : SSet.Spectrum.{0}}
    (h : ∀ n k, Subsingleton ((K.X (n + 1)).obj k)) (m : ℕ) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((SimplicialStabilisation.functor.obj K).X m).obj k) := by
  have hstage : ∀ r m l, Subsingleton ((stage K (r + 1) m).1.obj l) := by
    intro r
    induction r with
    | zero => exact fun m l => ⟨fun a b => Subtype.ext (SSet.hom_ext fun j =>
        ConcreteCategory.hom_ext _ _ fun p => (h m j).elim _ _)⟩
    | succ r ih => exact fun m l => ⟨fun a b => Subtype.ext (SSet.hom_ext fun j =>
        ConcreteCategory.hom_ext _ _ fun p => (ih (m + 1) j).elim _ _)⟩
  refine ⟨fun x y => ?_⟩
  have hlift : ∀ x : ((SimplicialStabilisation.functor.obj K).X m).obj k, ∀ᶠ r in Filter.atTop,
      ∃ a, (incl K r m).app k a = x := by
    intro x
    obtain ⟨r, a, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (system K m))) x
    exact Filter.eventually_atTop.2 ⟨r, fun s hs =>
      ⟨(trans K m hs).app k a, congrArg (fun φ => φ.app k a) (trans_incl K m hs)⟩⟩
  obtain ⟨r, ⟨⟨a, ha⟩, b, hb⟩, hr⟩ :=
    (((hlift x).and (hlift y)).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [← ha, ← hb, (hstage r m k).elim a b]

/-- A based monomorphism gives a monomorphism of loop objects. -/
theorem mono_loopMap {L L' : SSet.{0}} {ℓ : 𝟙_ SSet.{0} ⟶ L} {ℓ' : 𝟙_ SSet.{0} ⟶ L'}
    (f : L ⟶ L') [Mono f] (hf : ℓ ≫ f = ℓ') : Mono (LoopLevel.map f hf) :=
  ⟨fun u v h => SSet.loopLevel_hom_ext ((cancel_mono f).1
    ((LoopLevel.comp_map_loopEval u f hf).symm.trans
      ((congrArg (fun φ => (φ ▷ Δ[1]) ≫ SSet.loopEval) h).trans
        (LoopLevel.comp_map_loopEval v f hf))))⟩

/-- A spectrum whose adjoint structure maps are injective injects into its stabilisation. -/
theorem mono_unit_app {X : SSet.Spectrum.{0}} (h : ∀ n, Mono (X.adjointStructureMap n)) (m : ℕ) :
    Mono ((SimplicialStabilisation.unitNat.app X).app m) := by
  have hstep : ∀ r m, Mono (step X r m).1 := by
    intro r
    induction r with
    | zero => exact h
    | succ r ih =>
      intro m
      have := ih (m + 1)
      exact mono_loopMap _ (step X r (m + 1)).2
  have htrans : ∀ r : ℕ, Mono (trans X m r.zero_le) := by
    intro r
    induction r with
    | zero => rw [trans_refl]; infer_instance
    | succ r ih =>
      rw [← trans_trans X m r.zero_le r.le_succ, trans_succ]
      exact @mono_comp _ _ _ _ _ _ ih _ (hstep r m)
  refine (NatTrans.mono_iff_mono_app _).2 fun k => (CategoryTheory.mono_iff_injective _).2 ?_
  intro x y hxy
  obtain ⟨r, p, q, hpq⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (system X m)))).1 hxy
  obtain rfl := Subsingleton.elim p q
  refine (CategoryTheory.mono_iff_injective ((trans X m r.zero_le).app k)).1
    ((NatTrans.mono_iff_mono_app _).1 (htrans r) k) ?_
  exact hpq

/-- The structure map at a face of a simplex is the evaluation at that face of its adjoint. -/
theorem σ_map_eq (X : SSet.Spectrum.{0}) (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (u : (X.X n).obj k) (e : (Δ[1] : SSet.{0}).obj l) :
    (X.σ n).app l ((X.X n).map θ u, e) =
      (SSet.loopEval (L := X.X (n + 1)) (ℓ := X.base (n + 1))).app l
        ((SSet.SymmetricSpectrum.loopLevel (X.X (n + 1)) (X.base (n + 1))).map θ
          ((X.adjointStructureMap n).app k u), e) := by
  rw [← NatTrans.naturality_apply (X.adjointStructureMap n) θ u]
  have h : (X.adjointStructureMap n ▷ Δ[1]) ≫ SSet.loopEval = X.σ n :=
    SSet.whiskerRight_loopLift_loopEval (X.σ n) (X.σ_boundary n)
  conv_lhs => rw [← h]
  rfl

end SimplicialStabilisation

/-- `LY` is an Ω-spectrum of Kan complexes, for every spectrum `Y` of pointed spaces. -/
theorem isOmegaSpectrum_simplicialStabilisation (Y : SequentialSpectrum.{u}) :
    SSet.Spectrum.IsOmegaSpectrum (simplicialStabilisation.obj Y) :=
  SimplicialStabilisation.isOmegaSpectrum _ fun n =>
    TopCat.kanComplex_toSSet_obj (TopCat.of (Y.space n))

end CobordismProgram
