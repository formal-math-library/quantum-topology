import Canon.AlgebraicTopology.Spectrum.Symmetric.MappingCone
import Canon.AlgebraicTopology.Spectrum.Symmetric.Module

/-!
# Mapping cones of homomorphisms of modules

The mapping cone of a homomorphism `φ : M → N` of right modules over a symmetric ring spectrum of
spaces is a right module: `R` acts by `[t, x]·r = [t, x·r]` and `[y]·r = [y·r]`.

## Main definitions

* `ComplementaryLemmas.SymmetricModule.moduleCone`: the mapping cone.
* `ComplementaryLemmas.SymmetricModule.moduleConeInclusion`: the inclusion of `N`.
-/

open CategoryTheory OnePoint Topology SymmetricRingSpectrum SymmetricSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas.SymmetricModule

variable {R : SymmetricRingSpectrum.{u}} {M N : R.RightModule} (φ : M ⟶ N)

/-- The underlying map of symmetric spectra of a homomorphism. -/
abbrev underlying : M.toSymmetricSpectrum ⟶ N.toSymmetricSpectrum :=
  (RightModule.forgetToSpectrum R).map φ

/-- The levels of the mapping cone. -/
abbrev ConeLevel (n : ℕ) : Type u :=
  ContinuousMap.ReducedCone ((underlying φ).app n) (M.toSymmetricSpectrum.base n)

/-- The action of `R` on the levels of the mapping cone: `[t, x]·r = [t, x·r]`, `[y]·r = [y·r]`. -/
def coneAction (n m k : ℕ) (h : n + m = k) (c : ConeLevel φ n) (r : R.R m) : ConeLevel φ k :=
  Quot.lift (Sum.elim (fun p => Quot.mk _ (.inl (p.1, M.α n m k h p.2 r)))
    fun y => Quot.mk _ (.inr (N.α n m k h y r))) (by
      have hb : N.α n m k h (φ.f n (M.base n)) r = φ.f k (M.base k) :=
        (congrArg (N.α n m k h · r) (φ.f_base n)).trans
          ((N.α_base_left n m k h r).trans (φ.f_base k).symm)
      rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') e
      all_goals try exact e.elim
      refine Quot.sound ?_
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, hb⟩
      · exact .inr (.inl ⟨M.α_base_left _ _ _ _ _, hb⟩)
      · exact .inr (.inr ⟨rfl, (φ.f_α _ _ _ _ _ _).symm⟩)) c

/-- The action on the levels of the mapping cone is continuous on compact Hausdorff spaces. -/
theorem kcont_coneAction (n m k : ℕ) (h : n + m = k) : KContinuous.{u}
    fun p : ConeLevel φ n × R.R m => coneAction φ n m k h p.1 p.2 := by
  intro K g
  have hα (P : R.RightModule) : Continuous fun p : P.toSymmetricSpectrum.X n × K =>
      (P.α n m k h p.1 (g p.2).2 : P.toSymmetricSpectrum.X k) := by
    have := P.toSymmetricSpectrum.cg n
    have : CompactlyGeneratedSpace (P.toSymmetricSpectrum.X n × K) :=
      compactlyGeneratedSpace_prod_of_locallyCompactSpace
    exact continuous_from_uCompactlyGeneratedSpace _ fun L q => P.kcont_α n m k h
      ⟨fun l => ((q l).1, (g (q l).2).2), (continuous_fst.comp q.continuous).prodMk
        (continuous_snd.comp (g.continuous.comp (continuous_snd.comp q.continuous)))⟩
  have hc : Continuous fun p : ConeLevel φ n × K => coneAction φ n m k h p.1 (g p.2).2 := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
    have hq : Continuous fun x : unitInterval × M.toSymmetricSpectrum.X k ⊕
        N.toSymmetricSpectrum.X k => (Quot.mk _ x : ConeLevel φ k) := continuous_quot_mk
    have hs : Continuous (Sum.elim
        (fun q : (unitInterval × M.toSymmetricSpectrum.X n) × K => (Quot.mk _ (.inl (q.1.1,
          M.α n m k h q.1.2 (g q.2).2)) : ConeLevel φ k))
        (fun q : N.toSymmetricSpectrum.X n × K => (Quot.mk _ (.inr (N.α n m k h q.1 (g q.2).2)) :
          ConeLevel φ k))) :=
      (hq.comp (continuous_inl.comp ((continuous_fst.comp continuous_fst).prodMk
        ((hα M).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))).sumElim
        (hq.comp (continuous_inr.comp (hα N)))
    convert hs.comp Homeomorph.sumProdDistrib.continuous using 1
    funext ⟨c, s⟩
    rcases c with ⟨t, a⟩ | b <;> rfl
  exact hc.comp ((continuous_fst.comp g.continuous).prodMk continuous_id)

/-- **The mapping cone of a homomorphism** of right modules over a symmetric ring spectrum, the
mapping cone of the underlying map with the action `[t, x]·r = [t, x·r]`, `[y]·r = [y·r]`. -/
def moduleCone : R.RightModule where
  M := (mappingCone (underlying φ)).X
  cg := (mappingCone (underlying φ)).cg
  wh := (mappingCone (underlying φ)).wh
  base := (mappingCone (underlying φ)).base
  act := (mappingCone (underlying φ)).act
  act_base := (mappingCone (underlying φ)).act_base
  α := coneAction φ
  kcont_α := kcont_coneAction φ
  α_base_left n m k h r := congrArg (fun y => Quot.mk _ (Sum.inr y)) (N.α_base_left n m k h r)
  α_base_right n m k h := Quot.ind <| by
    rintro (⟨t, a⟩ | b)
    · exact (congrArg (fun a => Quot.mk _ (Sum.inl (t, a))) (M.α_base_right n m k h a)).trans
        (mappingCone_mk_inl_base (underlying φ) k t)
    · exact congrArg (fun y => Quot.mk _ (Sum.inr y)) (N.α_base_right n m k h b)
  α_equivariant n m k h γ τ := Quot.ind <| by
    rintro (⟨t, a⟩ | b) r
    · exact congrArg (fun a => Quot.mk _ (Sum.inl (t, a))) (M.α_equivariant n m k h γ τ a r)
    · exact congrArg (fun y => Quot.mk _ (Sum.inr y)) (N.α_equivariant n m k h γ τ b r)
  α_assoc n m p := Quot.ind <| by
    rintro (⟨t, a⟩ | b) r s
    · exact congrArg (fun a => Quot.mk _ (Sum.inl (t, a))) (M.α_assoc n m p a r s)
    · exact congrArg (fun y => Quot.mk _ (Sum.inr y)) (N.α_assoc n m p b r s)
  α_unit n := Quot.ind <| by
    rintro (⟨t, a⟩ | b)
    · exact congrArg (fun a => Quot.mk _ (Sum.inl (t, a))) (M.α_unit n a)
    · exact congrArg (fun y => Quot.mk _ (Sum.inr y)) (N.α_unit n b)

/-- The inclusion `N → C(φ)`. -/
def moduleConeInclusion : N ⟶ moduleCone φ :=
  ({ f := (mappingConeInclusion (underlying φ)).app
     f_base := fun _ => rfl
     f_act := fun _ _ _ => rfl
     f_α := fun _ _ _ _ _ _ => rfl } : RightModule.Hom R N (moduleCone φ))

variable (M N) in
/-- The constant homomorphism. -/
def constHom : M ⟶ N :=
  ({ f := fun q => ContinuousMap.const _ (N.base q)
     f_base := fun _ => rfl
     f_act := fun q γ _ => (N.act_base q γ).symm
     f_α := fun q a k h _ r => (N.α_base_left q a k h r).symm } : RightModule.Hom R M N)

variable (M N) in
/-- The retraction `[t, x] ↦ *`, `[y] ↦ y` of the mapping cone of a constant homomorphism. -/
def coneRetraction : moduleCone (constHom M N) ⟶ N :=
  ({ f := fun q => ⟨Quot.lift (Sum.elim (fun _ => N.base q) id) (by
        rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') e
        all_goals try exact e.elim
        rcases e with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl),
      continuous_quot_lift _ (continuous_const.sumElim continuous_id)⟩
     f_base := fun _ => rfl
     f_act := fun q γ => Quot.ind <| by
       rintro (⟨t, a⟩ | b)
       · exact (N.act_base q γ).symm
       · rfl
     f_α := fun q a k h => Quot.ind <| by
       rintro (⟨t, x⟩ | y) r
       · exact (N.α_base_left q a k h r).symm
       · rfl } : RightModule.Hom R (moduleCone (constHom M N)) N)

/-- The target is a retract of the mapping cone of a constant homomorphism. -/
theorem moduleConeInclusion_coneRetraction :
    moduleConeInclusion (constHom M N) ≫ coneRetraction M N = 𝟙 N :=
  rfl

/-- The contraction `r, [t, x] ↦ [t(1 - r), x]`, `r, [y] ↦ [1 - r, y]` of the mapping cone of the
identity. -/
def coneContraction (M : R.RightModule) (n : ℕ) : C(unitInterval × ConeLevel (𝟙 M) n,
    ConeLevel (𝟙 M) n) where
  toFun p := Quot.lift (Sum.elim (fun q => Quot.mk _ (.inl (q.1 * unitInterval.symm p.1, q.2)))
    fun y => Quot.mk _ (.inl (unitInterval.symm p.1, y))) (by
      have hb (t : unitInterval) : (Quot.mk _ (.inl (t, M.base n)) : ConeLevel (𝟙 M) n) =
          Quot.mk _ (.inr (M.base n)) := mappingCone_mk_inl_base (underlying (𝟙 M)) n t
      rintro (⟨t, a⟩ | b) (⟨t', a'⟩ | b') e
      all_goals try exact e.elim
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Sum.elim_inl, Sum.elim_inr, zero_mul]
        exact (Quot.sound (.inl ⟨rfl, rfl⟩)).trans (hb _).symm
      · exact (hb _).trans (hb _).symm
      · simp only [Sum.elim_inl, Sum.elim_inr, one_mul]) p.2
  continuous_toFun := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    have hq : Continuous fun x : unitInterval × M.toSymmetricSpectrum.X n ⊕
        M.toSymmetricSpectrum.X n => (Quot.mk _ x : ConeLevel (𝟙 M) n) := continuous_quot_mk
    have hs : Continuous (Sum.elim
        (fun q : unitInterval × (unitInterval × M.toSymmetricSpectrum.X n) =>
          (Quot.mk _ (.inl (q.2.1 * unitInterval.symm q.1, q.2.2)) : ConeLevel (𝟙 M) n))
        (fun q : unitInterval × M.toSymmetricSpectrum.X n =>
          (Quot.mk _ (.inl (unitInterval.symm q.1, q.2)) : ConeLevel (𝟙 M) n))) :=
      (hq.comp (continuous_inl.comp (by fun_prop))).sumElim
        (hq.comp (continuous_inl.comp (by fun_prop)))
    convert hs.comp Homeomorph.prodSumDistrib.continuous using 1
    funext ⟨r, c⟩
    rcases c with ⟨t, a⟩ | b <;> rfl

end ComplementaryLemmas.SymmetricModule
