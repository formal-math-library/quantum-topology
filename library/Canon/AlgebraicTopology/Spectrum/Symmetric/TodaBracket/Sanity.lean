import Canon.AlgebraicTopology.Spectrum.Symmetric.TodaBracket
import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Canon.Lemmas.ComplementaryLemmas.SymmetricModule.NotSemistable
import Canon.Lemmas.ComplementaryLemmas.SymmetricModule.SphereBracket

/-!
# Tests for left multiplications and representatives of Toda brackets
-/

namespace ComplementaryLemmas.SymmetricModule

universe u

open CategoryTheory SymmetricRingSpectrum

section TrueGroup

variable {X Y : SymmetricSpectrum.{u}} {k : ℤ}

/-- For a semistable spectrum the comparison homomorphism is bijective. -/
theorem comparison_bijective (h : X.IsSemistable) (k : ℤ) : Function.Bijective (comparison X k) :=
  ⟨fun x y e => by
    have := congrFun (congrFun (congrArg Subtype.val e) ⟨X, h⟩) (𝟙 X)
    exact (naiveMap_id x).symm.trans (this.trans (naiveMap_id y)),
    fun x => ⟨x.1 ⟨X, h⟩ (𝟙 X), Subtype.ext (funext fun E => funext fun f =>
      (x.2 ⟨X, h⟩ E (𝟙 X) f).symm.trans (congrArg (x.1 E) (Category.id_comp f)))⟩⟩

/-- For a semistable spectrum the value at the identity gives a class back. -/
theorem comparison_id (h : X.IsSemistable) (x : X.naiveHomotopyGroup k) :
    (comparison X k x).1 ⟨X, h⟩ (𝟙 X) = x :=
  naiveMap_id x

/-- The injection monoid does not change the true class. -/
theorem comparison_injectionRep (f : InjectionMonoid) (x : X.naiveHomotopyGroup k) :
    comparison X k (injectionRep X k f x) = comparison X k x :=
  Subtype.ext (funext fun E => funext fun g => (naiveMap_injectionRep g f x).trans
    (injectionRep_of_isSemistable E.2 k f _))

/-- In general the comparison homomorphism is not injective. -/
theorem not_injective_comparison : ¬ Function.Injective (comparison powerSpectrum 0) := fun h =>
  injectionRep_successor_ne (h (comparison_injectionRep _ _))

/-- **The true homotopy groups are the naive ones of a replacement:** for natural maps `X → QX` into
semistable spectra that are isomorphisms on the naive homotopy groups of semistable spectra, a true
class is the same as its value at `X → QX`. -/
theorem bijective_eval (Q : SymmetricSpectrum.{u} ⥤ SymmetricSpectrum.{u}) (η : ∀ X, X ⟶ Q.obj X)
    (hn : ∀ {X Y : SymmetricSpectrum.{u}} (f : X ⟶ Y), f ≫ η Y = η X ≫ Q.map f)
    (hQ : ∀ X, (Q.obj X).IsSemistable)
    (hη : ∀ X, X.IsSemistable → ∀ k, Function.Bijective (naiveMap (η X) k))
    (hQη : ∀ X k, Function.Bijective (naiveMap (Q.map (η X)) k)) (X : SymmetricSpectrum.{u})
    (k : ℤ) : Function.Bijective fun x : TrueGroup X k => x.1 ⟨Q.obj X, hQ X⟩ (η X) := by
  -- the values of a family at `X → E` and at `X → QX`
  have key (x : TrueGroup X k) (E : {E : SymmetricSpectrum.{u} // E.IsSemistable}) (f : X ⟶ E.1) :
      naiveMap (η E.1) k (x.1 E f) = naiveMap (Q.map f) k (x.1 ⟨Q.obj X, hQ X⟩ (η X)) :=
    (x.2 E ⟨Q.obj E.1, hQ E.1⟩ f (η E.1)).symm.trans ((congrArg (x.1 _) (hn f)).trans
      (x.2 ⟨Q.obj X, hQ X⟩ ⟨Q.obj E.1, hQ E.1⟩ (η X) (Q.map f)))
  refine ⟨fun x y h => Subtype.ext (funext fun E => funext fun f => (hη E.1 E.2 k).1
    ((key x E f).trans ((congrArg (naiveMap (Q.map f) k) h).trans (key y E f).symm))), fun t => ?_⟩
  obtain ⟨t', ht⟩ := (hQη X k).2 (naiveMap (η (Q.obj X)) k t)
  have hv (E : {E : SymmetricSpectrum.{u} // E.IsSemistable}) (f : X ⟶ E.1) :
      ∃ v, naiveMap (η E.1) k v = naiveMap (Q.map f) k t' := (hη E.1 E.2 k).2 _
  choose v hv using hv
  have hm (E F : {E : SymmetricSpectrum.{u} // E.IsSemistable}) (f : X ⟶ E.1) (g : E.1 ⟶ F.1) :
      v F (f ≫ g) = naiveMap g k (v E f) := (hη F.1 F.2 k).1 <| by
    rw [hv, Q.map_comp, naiveMap_comp, ← hv, ← naiveMap_comp, ← naiveMap_comp]
    exact congrArg (fun φ => naiveMap φ k (v E f)) (hn g).symm
  exact ⟨⟨v, hm⟩, (hη _ (hQ X) k).1 ((hv ⟨Q.obj X, hQ X⟩ (η X)).trans ht)⟩

/-- The true homotopy groups of a homotopy setting on symmetric spectra of spaces, with the naive
homotopy groups and semistable Ω-spectra. -/
theorem nonempty_trueHomotopy_equiv
    (S : SymmetricSpectrum.HomotopySetting.{u} SymmetricSpectrum.{u})
    (e : ∀ k X, (S.naive k).obj X ≃+ X.naiveHomotopyGroup k)
    (he : ∀ k {X Y : SymmetricSpectrum.{u}} (f : X ⟶ Y) (x : (S.naive k).obj X),
      e k Y ((S.naive k).map f x) = naiveMap f k (e k X x))
    (hS : ∀ X, S.IsOmegaSpectrum X → X.IsSemistable)
    (hη : ∀ X : SymmetricSpectrum.{u}, X.IsSemistable → ∀ k, IsIso ((S.naive k).map (S.η.app X)))
    (X : SymmetricSpectrum.{u}) (k : ℤ) :
    Nonempty ((S.trueHomotopy k).obj X ≃+ TrueGroup X k) := by
  have hb (k : ℤ) {X Y : SymmetricSpectrum.{u}} (f : X ⟶ Y) (h : IsIso ((S.naive k).map f)) :
      Function.Bijective (naiveMap f k) := by
    have h' : naiveMap f k = (e k Y) ∘ (S.naive k).map f ∘ (e k X).symm := funext fun x =>
      ((he k f _).trans (congrArg (naiveMap f k) ((e k X).apply_symm_apply x))).symm
    rw [h']
    exact (e k Y).bijective.comp ((ConcreteCategory.bijective_of_isIso _).comp
      (e k X).symm.bijective)
  have h := bijective_eval S.Q (fun X => S.η.app X) (fun f => S.η.naturality f)
    (fun X => hS _ (S.isOmegaSpectrum_Q X)) (fun X h k => hb k _ (hη X h k))
    (fun X k => hb k _ (S.isIso_naive k _ (S.stableEquivalence_Q _ (S.stableEquivalence_η X))
      (S.isOmegaSpectrum_Q _) (S.isOmegaSpectrum_Q _))) X k
  exact ⟨(e k (S.Q.obj X)).trans (AddEquiv.ofBijective (AddMonoidHom.mk' _ fun _ _ => rfl) h).symm⟩

end TrueGroup

section Classes

variable {R : SymmetricRingSpectrum.{u}} {M N : R.RightModule} {k : ℤ} {d n : ℕ}

/-- The homomorphism `π_k M → π_k N` that a homomorphism `M → N` induces. -/
def trueMap (φ : M ⟶ N) (k : ℤ) :
    TrueGroup M.toSymmetricSpectrum k →+ TrueGroup N.toSymmetricSpectrum k where
  toFun x := ⟨fun E f => x.1 E (underlying φ ≫ f), fun E F f g =>
    (congrArg (x.1 F) (Category.assoc (underlying φ) f g).symm).trans
      (x.2 E F (underlying φ ≫ f) g)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A homomorphism takes the class of a map to the class of the composite. -/
theorem trueMap_trueClass (φ : M ⟶ N) (h : (d : ℤ) = k + n)
    (f : GenLoop (Fin d) (M.M n) (M.base n)) :
    trueMap φ k (trueClass (X := M.toSymmetricSpectrum) h f) =
      trueClass (X := N.toSymmetricSpectrum) h (mapLoop φ f) :=
  Subtype.ext (funext fun _ => funext fun g => (naiveMap_comp (underlying φ) g _).trans
    (congrArg (naiveMap g k) (naiveMap_cls (underlying φ) _)))

/-- The true class of a nullhomotopic map is zero. -/
theorem trueClass_eq_zero {X : SymmetricSpectrum.{u}} (h : (d : ℤ) = k + n)
    {f : GenLoop (Fin d) (X.X n) (X.base n)} (H : Nullhomotopy f) : trueClass h f = 0 :=
  (congrArg (comparison X k) (cls_eq_zero_of_nullhomotopy h H)).trans (map_zero _)

end Classes

section LeftMultiplication

variable {R : SymmetricRingSpectrum.{u}} {M : R.RightModule} {k : ℤ} {d n : ℕ}

/-- **There is a left multiplication by `x`** if and only if `x` comes from a naive class. -/
theorem nonempty_leftMultiplication_iff (x : TrueGroup M.toSymmetricSpectrum k) :
    Nonempty (LeftMultiplication M x) ↔ x ∈ (comparison M.toSymmetricSpectrum k).range := by
  refine ⟨fun ⟨l⟩ => ⟨_, l.trueClass_hom⟩, fun ⟨y, hy⟩ => ?_⟩
  obtain ⟨p, -, -, rfl⟩ := LoopRep.exists_cls_eq y
  exact ⟨⟨p.level, p.dim, p.dim_eq, freeHom p.loop, hy⟩⟩

/-- **Left multiplication by** `x = ⟨f⟩` takes the product of the generator and a map `g` to
`f·g`. -/
theorem exists_mapLoop_loopProduct {x : TrueGroup M.toSymmetricSpectrum k}
    (l : LeftMultiplication M x) : ∃ f, trueClass l.d_eq f = x ∧
      ∀ {b m : ℕ} (g : GenLoop (Fin b) (R.R m) (R.base m)),
        mapLoop l.hom (loopProduct _ rfl rfl (freeLoop R l.n l.d) g) =
          loopProduct M rfl rfl f g :=
  ⟨mapLoop l.hom (freeLoop R l.n l.d), l.trueClass_hom, mapLoop_loopProduct _ _ _ _⟩

/-- **The class `x` is zero in** `M/xR`. -/
theorem trueMap_quotient {x : TrueGroup M.toSymmetricSpectrum k} (l : LeftMultiplication M x) :
    trueMap (show M ⟶ l.quotient from moduleConeInclusion l.hom) k x = 0 :=
  (congrArg (trueMap (moduleConeInclusion l.hom) k) l.trueClass_hom.symm).trans
    ((trueMap_trueClass _ _ _).trans (trueClass_eq_zero _ (coneNullhomotopy l.hom _)))

/-- **The module** `M` **is a retract of** `M/0R`. -/
theorem exists_retract_quotient (h : (d : ℤ) = k + n) :
    ∃ (i : M ⟶ LeftMultiplication.quotient ⟨n, d, h, constHom (freeModule R n d) M, rfl⟩)
      (r : _ ⟶ M), i ≫ r = 𝟙 M :=
  ⟨_, coneRetraction _ M, moduleConeInclusion_coneRetraction⟩

/-- **A free module modulo its generator is trivial:** for `M = F_n Sᵈ ∧ R` and the class `x` of the
generator, all true homotopy groups of `M/xR` are zero. -/
theorem subsingleton_trueGroup_quotient (h : (d : ℤ) = k + n) (j : ℤ) :
    Subsingleton (TrueGroup (LeftMultiplication.quotient
      ⟨n, d, h, 𝟙 (freeModule R n d), rfl⟩).toSymmetricSpectrum j) := by
  let Z := (moduleCone (𝟙 (freeModule R n d))).toSymmetricSpectrum
  have h₀ (j : ℤ) (x : Z.naiveHomotopyGroup j) : x = 0 := by
    obtain ⟨p, -, -, rfl⟩ := LoopRep.exists_cls_eq x
    exact cls_eq_zero_of_nullhomotopy p.dim_eq (coneIdNullhomotopy p.loop)
  have hs : Z.IsSemistable :=
    isSemistable_of_injectionRep fun j f x => (h₀ j _).trans (h₀ j x).symm
  have : Subsingleton (Z.naiveHomotopyGroup j) := ⟨fun x y => (h₀ j x).trans (h₀ j y).symm⟩
  exact (comparison_bijective hs j).2.subsingleton

end LeftMultiplication

section Bracket

variable {R : SymmetricRingSpectrum.{u}} {M N : R.RightModule} {k l j : ℤ} {a b c n m p : ℕ}
  {f : GenLoop (Fin a) (M.M n) (M.base n)} {g : GenLoop (Fin b) (R.R m) (R.base m)}
  {h : GenLoop (Fin c) (R.R p) (R.base p)}

/-- A homomorphism respects the class that two nullhomotopies give. -/
theorem trueMap_bracketClass (φ : M ⟶ N) (ha : (a : ℤ) = k + n) (hb : (b : ℤ) = l + m)
    (hc : (c : ℤ) = j + p) (H : Nullhomotopy (loopProduct M rfl rfl f g))
    (H' : Nullhomotopy (loopProduct R.toRightModule rfl rfl g h)) :
    trueMap φ _ (bracketClass ha hb hc H H') =
      bracketClass ha hb hc (H.mapProduct φ) H' :=
  (trueMap_trueClass _ _ _).trans (congrArg _ (mapLoop_bracketLoop φ H H'))

/-- **The class in the mapping cone.** Let `f = φ ∘ q` for a homomorphism `φ`, for example left
multiplication by `⟨f⟩`. In the mapping cone of `φ` the class of `H` and `H̄` is that of the product
of `H ∪ C(q·g)` and `h`. -/
theorem trueMap_bracketClass_cone (φ : N ⟶ M) (q : GenLoop (Fin a) (N.M n) (N.base n))
    (ha : (a : ℤ) = k + n) (hb : (b : ℤ) = l + m) (hc : (c : ℤ) = j + p)
    (H : Nullhomotopy (loopProduct M rfl rfl (mapLoop φ q) g))
    (H' : Nullhomotopy (loopProduct R.toRightModule rfl rfl g h))
    (hd : a + b + 1 + c = a + b + c + 1)
    (hq : ((a + b + c + 1 : ℕ) : ℤ) = 1 + k + l + j + (n + m + p : ℕ)) :
    trueMap (moduleConeInclusion φ) _ (bracketClass ha hb hc H H') =
      trueClass (X := (moduleCone φ).toSymmetricSpectrum) hq (loopProduct (moduleCone φ) hd rfl
        (glueNullhomotopies (H.mapProduct (moduleConeInclusion φ))
          ((coneNullhomotopy φ q).mulRight rfl rfl g)) h) :=
  (trueMap_trueClass _ _ _).trans (congrArg (comparison _ _) (LoopRep.cls_eq_of_homotopic
    ⟨_, coneInclusion_bracketLoop φ q H H' hd, rfl⟩))

/-- **A value:** for `f = h = 1` and the basepoint `g : S⁰ → S¹`, the constant nullhomotopy and the
one that runs through the circle give the unit `1 ∈ π_0 𝕊`. -/
theorem bracketClass_sphere : bracketClass (k := 0) (l := -1) (j := 0) rfl rfl rfl
    constNullhomotopy circleNullhomotopy =
      comparison sphereModule.toSymmetricSpectrum 0 (ringOne sphereSpectrum) :=
  congrArg (comparison sphereModule.toSymmetricSpectrum 0) cls_bracketLoop_sphere

/-- The unit is not zero in `π_0 𝕊`. -/
theorem comparison_ringOne_ne_zero :
    comparison sphereModule.toSymmetricSpectrum 0 (ringOne sphereSpectrum) ≠ 0 :=
  fun h => ringOne_sphere_ne_zero
    ((comparison_bijective isSemistable_sphere 0).1 (h.trans (map_zero _).symm))

end Bracket

end ComplementaryLemmas.SymmetricModule
