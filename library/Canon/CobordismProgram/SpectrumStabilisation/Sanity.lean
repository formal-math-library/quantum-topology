import Canon.CobordismProgram.InfiniteLoop.Sanity
import Canon.CobordismProgram.SpectrumStabilisation
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Bridge
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Omega
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# Tests of the Ω-spectrum of a spectrum

* The level `n` is, naturally, `Ω^∞ Σ^n Y`, the colimit of the singular loop spaces `Ω^k Y_(n+k)`:
  its components are `π_(-n) Y`, so the level `0` of the sphere spectrum is not connected and the
  levels above are.
* The adjoint structure maps of the stabilisation are isomorphisms: it is an Ω-spectrum.
* Kan levels give Kan levels.
* A spectrum whose adjoint structure maps are isomorphisms is its own stabilisation, so
  stabilising twice changes nothing.
* The level `0` of a spectrum is forgotten when the levels above it are one point.
-/

namespace CobordismProgram

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SpectrumStabilisationSanity

open SimplicialStabilisation

/-- The stabilisation is an Ω-spectrum. -/
theorem isIso_adjointStructureMap_stabilisation (Y : SequentialSpectrum.{0}) (m : ℕ) :
    IsIso ((simplicialStabilisation.obj Y).adjointStructureMap m) :=
  SimplicialStabilisation.isIso_adjointStructureMap _ m

/-- Its levels are Kan complexes. -/
theorem kanComplex_stabilisation (Y : SequentialSpectrum.{0}) (m : ℕ) :
    SSet.KanComplex ((simplicialStabilisation.obj Y).X m) :=
  SimplicialStabilisation.kanComplex _ (fun _ => TopCat.kanComplex_toSSet_obj _) m

/-- The steps of a spectrum with bijective adjoint structure maps are isomorphisms. -/
theorem isIso_step {X : SSet.Spectrum.{0}} (h : ∀ n, IsIso (X.adjointStructureMap n)) :
    ∀ r m, IsIso (step X r m).1 := by
  intro r
  induction r with
  | zero => exact h
  | succ r ih =>
    intro m
    have := ih (m + 1)
    have hb : (stage X (r + 1) (m + 1)).2 ≫ inv (step X r (m + 1)).1 = (stage X r (m + 1)).2 :=
      (IsIso.comp_inv_eq _).2 (step X r (m + 1)).2.symm
    refine ⟨⟨LoopLevel.map (inv (step X r (m + 1)).1) hb, ?_, ?_⟩⟩
    · exact (LoopLevel.map_map _ _ (step X r (m + 1)).2 hb (IsIso.hom_inv_id _)
        (Category.comp_id _)).trans LoopLevel.map_id
    · exact (LoopLevel.map_map _ _ hb (step X r (m + 1)).2 (IsIso.inv_hom_id _)
        (Category.comp_id _)).trans LoopLevel.map_id

/-- A spectrum with bijective adjoint structure maps is its own stabilisation. -/
theorem isIso_unit_app {X : SSet.Spectrum.{0}} (h : ∀ n, IsIso (X.adjointStructureMap n))
    (m : ℕ) : IsIso ((unitNat.app X).app m) := by
  have hstep := isIso_step h
  have htrans : ∀ r : ℕ, IsIso (trans X m r.zero_le) := by
    intro r
    induction r with
    | zero => rw [trans_refl]; infer_instance
    | succ r ih =>
      rw [← trans_trans X m r.zero_le r.le_succ, trans_succ]
      exact IsIso.comp_isIso' ih (hstep r m)
  let c : Cocone (system X m) :=
    { pt := (stage X 0 m).1
      ι :=
        { app := fun r => @inv _ _ _ _ (trans X m r.zero_le) (htrans r)
          naturality := fun r s p => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine (congrArg (· ≫ _) (system_map_eq X m p)).trans ?_
            exact (@IsIso.comp_inv_eq _ _ _ _ _ _ (htrans s) _ _).2
              ((@IsIso.eq_inv_comp _ _ _ _ _ _ (htrans r) _ _).2
                (trans_trans X m r.zero_le (leOfHom p))) } }
  refine ⟨⟨colimit.desc _ c, ?_, colimit.hom_ext fun r => ?_⟩⟩
  · exact (colimit.ι_desc c 0).trans (@IsIso.inv_eq_of_hom_inv_id _ _ _ _ _ (htrans 0) _
      ((Category.comp_id _).trans (trans_refl X m 0)))
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (colimit.ι_desc c r))).trans ?_
    exact ((@IsIso.inv_comp_eq _ _ _ _ _ _ (htrans r) _ _).2 (trans_incl X m r.zero_le).symm).trans
      (Category.comp_id _).symm

/-- A spectrum whose singular complex has bijective adjoint structure maps is its own
stabilisation. -/
theorem isIso_stabilisationUnit_app {Y : SequentialSpectrum.{0}}
    (h : ∀ n, IsIso ((singularSpectrum.obj Y).adjointStructureMap n)) (m : ℕ) :
    IsIso ((simplicialStabilisationUnit.app Y).app m) :=
  isIso_unit_app h m

/-- Stabilising twice changes nothing. -/
theorem isIso_unit_stabilisation (Y : SequentialSpectrum.{0}) (m : ℕ) :
    IsIso ((unitNat.app (simplicialStabilisation.obj Y)).app m) :=
  isIso_unit_app (isIso_adjointStructureMap_stabilisation Y) m

/-- The stabilisation of a spectrum with a single point in every level above the `0`-th has at
most one simplex in every degree of every level. -/
theorem subsingleton_stabilisation {Y : SequentialSpectrum.{0}}
    (h : ∀ n, Subsingleton (Y.space (n + 1))) (m : ℕ) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((simplicialStabilisation.obj Y).X m).obj k) :=
  SimplicialStabilisation.subsingleton_level (K := singularSpectrum.obj Y)
    (fun n l => ⟨fun _ _ => (TopCat.toSSetObjEquiv _ l).injective
      (ContinuousMap.ext fun _ => (h n).elim _ _)⟩) m k

/-- A spectrum whose singular complex has injective adjoint structure maps injects into its
stabilisation. -/
theorem mono_stabilisation_unit {Y : SequentialSpectrum.{0}}
    (h : ∀ n, Mono ((singularSpectrum.obj Y).adjointStructureMap n)) (m : ℕ) :
    Mono ((simplicialStabilisationUnit.app Y).app m) :=
  SimplicialStabilisation.mono_unit_app h m

/-- The level `n` is the colimit of the singular loop spaces `Ω^k Y_(n+k)`. -/
noncomputable def levelIso (Y : SequentialSpectrum.{0}) (n : ℕ) :
    (simplicialStabilisation.obj Y).X n ≅ infiniteLoop.obj (spectrumShift Y n) :=
  have := isIso_stabilisationBridge_app Y n
  (asIso ((stabilisationBridge.app Y).app n)).symm

/-- That identification is natural, and the unit becomes the inclusion of `Y_n` as `Ω^0 Y_n`. -/
theorem levelIso_natural {Y Y' : SequentialSpectrum.{0}} (f : Y ⟶ Y') (n : ℕ) :
    (simplicialStabilisation.map f).app n ≫ (levelIso Y' n).hom =
        (levelIso Y n).hom ≫ infiniteLoop.map (spectrumShiftMap f n) ∧
      (simplicialStabilisationUnit.app Y).app n ≫ (levelIso Y n).hom =
        (stabilisationUnit.app Y).app n := by
  refine ⟨(Iso.eq_inv_comp (levelIso Y n).symm).2 ?_, (Iso.comp_inv_eq (levelIso Y n).symm).2 ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq (levelIso Y' n).symm).2 ?_)
    exact (congrArg (fun g => SSet.Spectrum.Hom.app g n) (stabilisationBridge.naturality f)).symm
  · exact (congrArg (fun g => SSet.Spectrum.Hom.app g n) (stabilisationUnit_bridge Y)).symm

open InfiniteLoopSanity in
/-- The stages of the shift by `n` are those of the spectrum with the index moved by `n`. -/
theorem nonempty_directLimit_shift_index (Y : SequentialSpectrum.{0}) (n a b : ℕ) :
    Nonempty (DirectLimit ((spectrumShift Y n).Stage a b) ((spectrumShift Y n).bonding a b) ≃
      DirectLimit (Y.Stage a (n + b)) (Y.bonding a (n + b))) := by
  let c : ∀ j, (spectrumShift Y n).Stage a b j ≃* Y.Stage a (n + b) j := fun j =>
    castStage Y rfl (Nat.add_assoc n b j).symm
  have hc : ∀ (i j : ℕ) (h : i ≤ j) (x : (spectrumShift Y n).Stage a b i),
      c j ((spectrumShift Y n).bonding a b i j h x) = Y.bonding a (n + b) i j h (c i x) := by
    intro i j h x
    induction j, h using Nat.le_induction with
    | base => simp only [SequentialSpectrum.bonding_self]
    | succ j h ih =>
      rw [(spectrumShift Y n).bonding_succ a b h, Y.bonding_succ a (n + b) h, ← ih]
      exact castStage_suspensionHom Y (m := a + 2 + j) rfl (Nat.add_assoc n b j).symm rfl _ _
  let F : DirectLimit ((spectrumShift Y n).Stage a b) ((spectrumShift Y n).bonding a b) →
      DirectLimit (Y.Stage a (n + b)) (Y.bonding a (n + b)) :=
    DirectLimit.lift _ (fun j x => ⟦⟨j, c j x⟩⟧) fun i j h x => by
      rw [hc i j h]
      exact (DirectLimit.mk_apply (f := Y.bonding a (n + b)) i j _ h).symm
  let G : DirectLimit (Y.Stage a (n + b)) (Y.bonding a (n + b)) →
      DirectLimit ((spectrumShift Y n).Stage a b) ((spectrumShift Y n).bonding a b) :=
    DirectLimit.lift _ (fun j x => ⟦⟨j, (c j).symm x⟩⟧) fun i j h x => by
      rw [show (c j).symm (Y.bonding a (n + b) i j h x) =
          (spectrumShift Y n).bonding a b i j h ((c i).symm x) from (c j).injective (by
        rw [MulEquiv.apply_symm_apply, hc i j h, MulEquiv.apply_symm_apply])]
      exact (DirectLimit.mk_apply (f := (spectrumShift Y n).bonding a b) i j _ h).symm
  refine ⟨⟨F, G, ?_, ?_⟩⟩
  · exact DirectLimit.induction _ fun j x =>
      congrArg (fun y => (⟦⟨j, y⟩⟧ : DirectLimit ((spectrumShift Y n).Stage a b)
        ((spectrumShift Y n).bonding a b))) ((c j).symm_apply_apply x)
  · exact DirectLimit.induction _ fun j x =>
      congrArg (fun y => (⟦⟨j, y⟩⟧ : DirectLimit (Y.Stage a (n + b)) (Y.bonding a (n + b))))
        ((c j).apply_symm_apply x)

/-- **The components of the level `n` are the stable homotopy group `π_(-n) Y`**, the colimit of
the groups `π_k (Y_(n+k))`. -/
theorem nonempty_π₀_level_equiv_homotopyGroup (Y : SequentialSpectrum.{0}) (n : ℕ) :
    Nonempty (((simplicialStabilisation.obj Y).X n).π₀ ≃ Y.homotopyGroup (-(n : ℤ))) := by
  obtain ⟨e⟩ := InfiniteLoopSanity.nonempty_π₀_infiniteLoop_equiv_homotopyGroup_zero
    (spectrumShift Y n)
  have gen : ∀ a a' b : ℕ, a = 0 → a' = 0 → b = n + 2 → Nonempty
      (DirectLimit ((spectrumShift Y n).Stage a 2) ((spectrumShift Y n).bonding a 2) ≃
        DirectLimit (Y.Stage a' b) (Y.bonding a' b)) := by
    rintro a a' b rfl rfl rfl
    exact nonempty_directLimit_shift_index Y n 0 2
  obtain ⟨f⟩ := gen 0 (-(n : ℤ)).toNat ((-(-(n : ℤ))).toNat + 2) rfl (by omega) (by omega)
  exact ⟨((SSet.π₀Functor.mapIso (levelIso Y n)).toEquiv.trans e).trans f⟩

/-- The level `0` of the stabilised sphere spectrum is not connected, the levels above are. -/
theorem π₀_level_sphereSpectrum :
    Nontrivial ((simplicialStabilisation.obj SequentialSpectrum.sphereSpectrum.{0}).X 0).π₀ ∧
      ∀ n : ℕ, 0 < n → Subsingleton
        ((simplicialStabilisation.obj SequentialSpectrum.sphereSpectrum.{0}).X n).π₀ := by
  have : Nontrivial (SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup (-((0 : ℕ) : ℤ))) :=
    inferInstanceAs (Nontrivial (SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup 0))
  refine ⟨(nonempty_π₀_level_equiv_homotopyGroup _ 0).some.nontrivial, fun n hn => ?_⟩
  have := SequentialSpectrum.subsingleton_homotopyGroup_sphereSpectrum_of_neg.{0} (-(n : ℤ))
    (by omega)
  exact (nonempty_π₀_level_equiv_homotopyGroup _ n).some.subsingleton

/-- The vertex `[·, true]` of the level `0` of the singular sphere spectrum. -/
noncomputable def sphereVertex :
    ((singularSpectrum.obj SequentialSpectrum.sphereSpectrum.{0}).X 0) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm (SequentialSpectrum.sphereLoop.{0} 0 Fin.elim0)

open InfiniteLoopSanity in
/-- If the unit carries two points of the level `0` into one component, then any two sequences of
their iterated suspensions are homotopic from some stage on. -/
theorem exists_homotopic_of_π₀_mk_unit_eq {Y : SequentialSpectrum.{0}}
    (γ δ : ∀ m, GenLoop (Fin m) (Y.space m) (Y.base m))
    (hγ : ∀ m, Y.suspendLoop m m (γ m) = γ (m + 1))
    (hδ : ∀ m, Y.suspendLoop m m (δ m) = δ (m + 1))
    (h : SSet.π₀.mk (((simplicialStabilisationUnit.app Y).app 0).app (op ⦋0⦌)
        (TopCat.toSSetObj₀Equiv.symm (γ 0 Fin.elim0))) =
      SSet.π₀.mk (((simplicialStabilisationUnit.app Y).app 0).app (op ⦋0⦌)
        (TopCat.toSSetObj₀Equiv.symm (δ 0 Fin.elim0)))) :
    ∃ l, GenLoop.Homotopic (γ (l + 2)) (δ (l + 2)) := by
  have e := congrArg (SSet.mapπ₀ ((levelIso Y 0).hom ≫ infiniteLoop.map (shiftZeroIso Y).hom)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  have point : ∀ β : loopStage Y 0, ((levelIso Y 0).hom ≫
      infiniteLoop.map (shiftZeroIso Y).hom).app (op ⦋0⦌)
        (((simplicialStabilisationUnit.app Y).app 0).app (op ⦋0⦌)
          (TopCat.toSSetObj₀Equiv.symm (β Fin.elim0))) =
      (colimit.ι (loopSystem Y) 0).app _ (loopVertex β) := fun β => by
    refine (congrArg ((infiniteLoop.map (shiftZeroIso Y).hom).app _)
      (congrArg (fun g => g.app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm (β Fin.elim0)))
        (levelIso_natural (𝟙 Y) 0).2)).trans ?_
    refine (infiniteLoop_map_ι (shiftZeroIso Y).hom _).trans ?_
    exact congrArg (fun β' => (colimit.ι (loopSystem Y) 0).app _ (loopVertex β'))
      (GenLoop.ext (⟨ContinuousMap.const _ (β Fin.elim0), fun _ ⟨i, _⟩ => i.elim0⟩ : loopStage Y 0)
        β fun v => congrArg β (Subsingleton.elim Fin.elim0 v))
  have e' : SSet.π₀.mk (X := infiniteLoop.obj Y) ((colimit.ι (loopSystem Y) 0).app _
      (loopVertex (γ 0))) = SSet.π₀.mk ((colimit.ι (loopSystem Y) 0).app _ (loopVertex (δ 0))) :=
    (congrArg SSet.π₀.mk (point (γ 0)).symm).trans (e.trans (congrArg SSet.π₀.mk (point (δ 0))))
  obtain ⟨l, hl₀, hl₁, e''⟩ := exists_laterComponent_eq (E := Y) e'
  have push : ∀ (β : ∀ m, GenLoop (Fin m) (Y.space m) (Y.base m)),
      (∀ m, Y.suspendLoop m m (β m) = β (m + 1)) → ∀ m,
        ((loopSystem Y).map (homOfLE (Nat.zero_le m))).app _ (loopVertex (β 0)) =
          loopVertex (β m) := by
    intro β hβ m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← push_push m.zero_le m.le_succ, ih]
      simp only [loopSystem]
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact TopCat.toSSetObj₀Equiv.injective (hβ m)
  refine ⟨l, (loopVertex_component_iff _ _).1 ?_⟩
  exact (congrArg SSet.π₀.mk (push γ hγ (l + 2))).symm.trans
    ((laterComponent_congr e'' (Nat.le_add_right l 2)).trans
      (congrArg SSet.π₀.mk (push δ hδ (l + 2))))

/-- The unit carries the fundamental point of the sphere spectrum out of the component of the
base point, as the collapse of a cube onto a sphere is not null-homotopic. -/
theorem π₀_mk_unit_sphereVertex_ne :
    SSet.π₀.mk (((simplicialStabilisationUnit.app SequentialSpectrum.sphereSpectrum.{0}).app 0).app
        (op ⦋0⦌) sphereVertex) ≠
      SSet.π₀.mk (((simplicialStabilisation.obj SequentialSpectrum.sphereSpectrum.{0}).base 0).app
        (op ⦋0⦌) PUnit.unit) := by
  intro h
  let S := SequentialSpectrum.sphereSpectrum.{0}
  obtain ⟨l, hl⟩ := exists_homotopic_of_π₀_mk_unit_eq (Y := S) SequentialSpectrum.sphereLoop
    (fun _ => GenLoop.const) SequentialSpectrum.sphereFundamentalLoops.suspendLoop_loop
    (fun m => S.suspendLoop_const m m)
    (h.trans (congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) PUnit.unit)
      ((simplicialStabilisationUnit.app S).base 0).symm)))
  exact SequentialSpectrum.sphereLoop_not_homotopic_const (l + 1).succ_pos hl

end SpectrumStabilisationSanity

end CobordismProgram
