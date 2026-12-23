import Canon.Lemmas.ComplementaryLemmas.SymmetricModule.Cone
import Canon.Lemmas.ComplementaryLemmas.SymmetricModule.Glue

/-!
# Glued nullhomotopies in a mapping cone

Let `φ : P → M` be a homomorphism of right modules, `f = φ ∘ q` for a based map `q : Sᵃ → P_n`, and
`H`, `H̄` nullhomotopies of `f·g` and `g·h`. In the mapping cone of `φ` the based map
`(H·Sᶜ) ∪ (Sᵃ·H̄)` is homotopic to the product of `H ∪ C(q·g)` and `h`.

## Main results

* `ComplementaryLemmas.SymmetricModule.coneInclusion_bracketLoop`
-/

open CategoryTheory OnePoint Topology SymmetricRingSpectrum SymmetricSpectrum
open scoped unitInterval

noncomputable section

universe u

namespace ComplementaryLemmas.SymmetricModule

variable {R : SymmetricRingSpectrum.{u}} {M N P : R.RightModule} {a b c n m p : ℕ}

/-- The composite of a based map and a homomorphism. -/
def mapLoop (φ : M ⟶ N) (f : GenLoop (Fin a) (M.M n) (M.base n)) :
    GenLoop (Fin a) (N.M n) (N.base n) :=
  ⟨(φ.f n).comp f.1, fun t ht => (congrArg (φ.f n) (f.2 t ht)).trans (φ.f_base n)⟩

/-- The composite of a nullhomotopy and a homomorphism. -/
def Nullhomotopy.map (φ : M ⟶ N) {f : GenLoop (Fin a) (M.M n) (M.base n)} (H : Nullhomotopy f) :
    Nullhomotopy (mapLoop φ f) :=
  (H.compContinuousMap (φ.f n)).cast rfl (ContinuousMap.ext fun _ => φ.f_base n)

/-- A homomorphism respects the geometric product. -/
theorem mapLoop_loopProduct (φ : M ⟶ N) {d k : ℕ} (hd : a + b = d) (hk : n + m = k)
    (f : GenLoop (Fin a) (M.M n) (M.base n)) (g : GenLoop (Fin b) (R.R m) (R.base m)) :
    mapLoop φ (loopProduct M hd hk f g) = loopProduct N hd hk (mapLoop φ f) g :=
  GenLoop.ext _ _ fun _ => φ.f_α _ _ _ _ _ _

/-- The nullhomotopy of `(φ ∘ f)·g` that one of `f·g` gives. -/
def Nullhomotopy.mapProduct (φ : M ⟶ N) {f : GenLoop (Fin a) (M.M n) (M.base n)}
    {g : GenLoop (Fin b) (R.R m) (R.base m)} (H : Nullhomotopy (loopProduct M rfl rfl f g)) :
    Nullhomotopy (loopProduct N rfl rfl (mapLoop φ f) g) :=
  (H.map φ).cast (congrArg Subtype.val (mapLoop_loopProduct φ rfl rfl f g)) rfl

/-- A homomorphism respects glued maps. -/
theorem mapLoop_bracketLoop (φ : M ⟶ N) {f : GenLoop (Fin a) (M.M n) (M.base n)}
    {g : GenLoop (Fin b) (R.R m) (R.base m)} {h : GenLoop (Fin c) (R.R p) (R.base p)}
    (H : Nullhomotopy (loopProduct M rfl rfl f g))
    (H' : Nullhomotopy (loopProduct R.toRightModule rfl rfl g h)) :
    mapLoop φ (bracketLoop H H') = bracketLoop (H.mapProduct φ) H' :=
  GenLoop.ext _ _ fun t => by
    refine (congrArg (φ.f _) (glueNullhomotopies_apply _ _ t)).trans
      (Eq.trans ?_ (glueNullhomotopies_apply _ _ t).symm)
    split_ifs
    · exact φ.f_α _ _ _ _ _ _
    · exact φ.f_α _ _ _ _ _ _

/-- The nullhomotopy `(t, s) ↦ [1 - t, q(s)]` of `φ ∘ q` in the mapping cone of `φ`. -/
def coneNullhomotopy (φ : P ⟶ M) (q : GenLoop (Fin a) (P.M n) (P.base n)) :
    Nullhomotopy (mapLoop (moduleConeInclusion φ) (mapLoop φ q)) where
  toFun s := (Quot.mk _ (.inl (σ s.1, q s.2)) : ConeLevel φ n)
  continuous_toFun := by
    have hq : Continuous fun x : unitInterval × P.toSymmetricSpectrum.X n ⊕
        M.toSymmetricSpectrum.X n => (Quot.mk _ x : ConeLevel φ n) := continuous_quot_mk
    exact hq.comp (continuous_inl.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (q.1.continuous.comp continuous_snd)))
  map_zero_left _ := Quot.sound (.inr (.inr ⟨unitInterval.symm_zero, rfl⟩))
  map_one_left _ := Quot.sound (.inl ⟨unitInterval.symm_one, (φ.f_base n).symm⟩)
  prop' _ t ht := Quot.sound (.inr (.inl ⟨q.2 t ht, congrArg (φ.f n) (q.2 t ht)⟩))

/-- **A glued map in the mapping cone.** For `f = φ ∘ q` the image of `(H·Sᶜ) ∪ (Sᵃ·H̄)` in the
mapping cone of `φ` is homotopic to the product of `H ∪ C(q·g)` and `h`. -/
theorem coneInclusion_bracketLoop (φ : P ⟶ M) (q : GenLoop (Fin a) (P.M n) (P.base n))
    {g : GenLoop (Fin b) (R.R m) (R.base m)} {h : GenLoop (Fin c) (R.R p) (R.base p)}
    (H : Nullhomotopy (loopProduct M rfl rfl (mapLoop φ q) g))
    (H' : Nullhomotopy (loopProduct R.toRightModule rfl rfl g h))
    (hd : a + b + 1 + c = a + b + c + 1) :
    GenLoop.Homotopic (mapLoop (moduleConeInclusion φ) (bracketLoop H H'))
      (loopProduct (moduleCone φ) hd rfl (glueNullhomotopies (H.mapProduct (moduleConeInclusion φ))
        ((coneNullhomotopy φ q).mulRight rfl rfl g)) h) := by
  rw [mapLoop_bracketLoop]
  exact bracketLoop_homotopic _ _ _ hd

/-- **The mapping cone of the identity is contractible:** every based map has a nullhomotopy. -/
def coneIdNullhomotopy (f : GenLoop (Fin a) ((moduleCone (𝟙 M)).M n) ((moduleCone (𝟙 M)).base n)) :
    Nullhomotopy f where
  toContinuousMap := (coneContraction M n).comp ((ContinuousMap.id _).prodMap f.1)
  map_zero_left t := by
    change coneContraction M n (0, f t) = f t
    induction f t using Quot.ind with | _ c
    rcases c with ⟨s, x⟩ | y
    · exact congrArg (fun s => Quot.mk _ (Sum.inl (s, x))) (by rw [unitInterval.symm_zero, mul_one])
    · exact Quot.sound (.inr (.inr ⟨unitInterval.symm_zero, rfl⟩))
  map_one_left t := by
    change coneContraction M n (1, f t) = _
    induction f t using Quot.ind with | _ c
    rcases c with ⟨s, x⟩ | y
    · exact Quot.sound (.inl ⟨by rw [unitInterval.symm_one, mul_zero], rfl⟩)
    · exact Quot.sound (.inl ⟨unitInterval.symm_one, rfl⟩)
  prop' r t ht := by
    change coneContraction M n (r, f t) = f t
    rw [show f t = _ from f.2 t ht]
    exact Quot.sound (.inr (.inl ⟨rfl, rfl⟩))

end ComplementaryLemmas.SymmetricModule
