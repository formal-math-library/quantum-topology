import Canon.AlgebraicGeometry.AbelianVariety.DeRhamComplex
import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.PDThickening

universe u

open CategoryTheory AlgebraicGeometry Ideal
open CompatibleDividedPowerEnvelope.Completion
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.Crystalline

variable (p : ℕ) [hp : Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

omit [PerfectRing k p] in
theorem charZero_wittVector : CharZero (WittVector p k) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.out.ne_one
  rw [Nat.cast_mul, Nat.cast_pow] at hn
  refine mul_ne_zero (pow_ne_zero e (WittVector.p_nonzero p k)) (fun hm => hpm ?_) hn
  have h := congrArg WittVector.constantCoeff hm
  rwa [map_natCast, map_zero, CharP.cast_eq_zero_iff k p] at h

/-- `n! (pⁿ/n!) = pⁿ` in a `p`-adically complete ring. -/
theorem factorial_mul_dpowCoeff (S : Type u) [CommRing S] [IsAdicComplete (span {(p : S)}) S]
    (n : ℕ) : (n.factorial : S) * dpowCoeff S p n = (p : S) ^ n := by
  have h := (PadicInt.dividedPowers p).factorial_mul_dpow_eq_pow (n := n)
    (mem_span_singleton_self (p : ℤ_[p]))
  rw [dpowCoeff, ← map_natCast (padicIntHom S p), ← map_mul, h, map_pow, map_natCast]

open scoped Classical in
/-- The divided powers `γ_n(x) = xⁿ/n!` of the ideal `(p)` of `W(k)`. -/
def dividedPowers : DividedPowers (span {(p : WittVector p k)}) :=
  haveI := charZero_wittVector p k
  haveI : CharZero (FractionRing (WittVector p k)) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (WittVector p k) _)
  haveI hp0 : (p : FractionRing (WittVector p k)) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  .ofInjective _ ⊤ (algebraMap (WittVector p k) (FractionRing (WittVector p k)))
    (IsFractionRing.injective _ _) (DividedPowers.RatAlgebra.dividedPowers ⊤)
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast, span_singleton_eq_top]
        exact isUnit_iff_ne_zero.2 hp0)
    fun n x hx => by
      obtain ⟨a, rfl⟩ := mem_span_singleton'.1 hx
      refine ⟨a ^ n * dpowCoeff (WittVector p k) p n, fun hn => mul_mem_left _ _ ?_, ?_⟩
      · obtain ⟨b, hb⟩ := mem_span_singleton'.1 ((PadicInt.dividedPowers p).dpow_mem hn
          (mem_span_singleton_self (p : ℤ_[p])))
        rw [dpowCoeff, ← hb, map_mul, map_natCast]
        exact mul_mem_left _ _ (mem_span_singleton_self _)
      · have h := congrArg (algebraMap (WittVector p k) (FractionRing (WittVector p k)))
          (factorial_mul_dpowCoeff p (WittVector p k) n)
        rw [map_mul, map_pow, map_natCast, map_natCast] at h
        rw [DividedPowers.RatAlgebra.dpow_apply, if_pos Submodule.mem_top, Ring.inverse_eq_inv',
          map_mul, map_mul, map_pow, map_natCast, mul_pow, ← h]
        have : (n.factorial : FractionRing (WittVector p k)) ≠ 0 :=
          Nat.cast_ne_zero.2 n.factorial_ne_zero
        field_simp

/-- Witt vector Frobenius fixes the divided powers of `p`. -/
theorem frobenius_dividedPowers (n : ℕ) :
    WittVector.frobenius (dividedPowers p k n p) = dividedPowers p k n p := by
  have := charZero_wittVector p k
  have h := (dividedPowers p k).factorial_mul_dpow_eq_pow (n := n)
    (mem_span_singleton_self (p : WittVector p k))
  have hn : (n.factorial : WittVector p k) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  refine mul_left_cancel₀ hn ?_
  rw [h, ← map_natCast WittVector.frobenius n.factorial, ← map_mul, h, map_pow, map_natCast]

variable {k}

/-- A `k`-algebra as a `W(k)`-algebra, through `W(k) → k`. -/
@[instance_reducible]
def residueAlgebra (V : Type u) [CommRing V] [Algebra k V] : Algebra (WittVector p k) V :=
  ((algebraMap k V).comp WittVector.constantCoeff).toAlgebra

attribute [local instance] residueAlgebra

omit [PerfectRing k p] in
/-- In a `k`-algebra the elements of `(p) ⊆ W(k)` vanish. -/
theorem algebraMap_eq_zero (V : Type u) [CommRing V] [Algebra k V] {c : WittVector p k}
    (hc : c ∈ span {(p : WittVector p k)}) : algebraMap (WittVector p k) V c = 0 := by
  obtain ⟨a, rfl⟩ := mem_span_singleton'.1 hc
  change algebraMap k V (WittVector.constantCoeff _) = 0
  rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, map_zero]

variable (X : Over (Spec (.of k)))

/-- An affine object `Spec V → Spec D` of the crystalline site of `X` over `W(k)`: a thickening with
divided powers, on which `p` is nilpotent, of an affine scheme `Spec V` over `X`. -/
structure Thickening where
  /-- The functions on the scheme over `X`. -/ residue : Type u
  [commRing : CommRing residue]
  [algebra : Algebra k residue]
  /-- The map to `X`. -/
  point : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k residue))) ⟶ X
  /-- The thickening with divided powers, compatible with those of `(p)`. -/
  toPDThickening : Algebra.PDThickening.{u, u, u} (WittVector p k) residue
    (p : WittVector p k) (dividedPowers p k)
  isNilpotent : IsNilpotent (p : toPDThickening.carrier)

namespace Thickening

variable {p X}

instance (T : Thickening p X) : CommRing T.residue := T.commRing

instance (T : Thickening p X) : Algebra k T.residue := T.algebra

/-- The functions on a thickening. -/
abbrev sections (T : Thickening p X) : Type u := T.toPDThickening.carrier

theorem left_comp_hom (T : Thickening p X) :
    T.point.left ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k T.residue)) :=
  Over.w T.point

/-- The restriction of functions from a thickening to the scheme over `X`. -/
def proj (T : Thickening p X) : T.sections →+* T.residue := T.toPDThickening.θ.toRingHom

/-- The divided powers of the ideal of a thickening. -/
def dpow (T : Thickening p X) : DividedPowers (RingHom.ker T.proj) := T.toPDThickening.dpow

/-- A morphism of affine thickenings over `X`, written with functions. -/
@[ext]
structure Hom (T T' : Thickening p X) where
  /-- The map of functions. -/ map : T.sections →ₐ[WittVector p k] T'.sections
  /-- The map of functions on the schemes over `X`. -/ residueMap : T.residue →ₐ[k] T'.residue
  comm (x : T.sections) : T'.toPDThickening.θ (map x) = residueMap (T.toPDThickening.θ x)
  isDPMorphism : DividedPowers.IsDPMorphism T.toPDThickening.dpow T'.toPDThickening.dpow
    map.toRingHom
  point_comp : Spec.map (CommRingCat.ofHom residueMap.toRingHom) ≫ T.point.left = T'.point.left

instance : Category (Thickening p X) where
  Hom := Hom
  id T :=
    { map := AlgHom.id _ _
      residueMap := AlgHom.id _ _
      comm _ := rfl
      isDPMorphism := (DividedPowers.DPMorphism.id T.toPDThickening.dpow).isDPMorphism
      point_comp := by
        change Spec.map (𝟙 (CommRingCat.of T.residue)) ≫ _ = _
        rw [Spec.map_id]
        exact Category.id_comp _ }
  comp f g :=
    { map := g.map.comp f.map
      residueMap := g.residueMap.comp f.residueMap
      comm x := by rw [AlgHom.comp_apply, g.comm, f.comm]; rfl
      isDPMorphism := g.isDPMorphism.comp _ f.isDPMorphism
      point_comp := by
        rw [← g.point_comp, ← f.point_comp, ← Category.assoc, ← Spec.map_comp]; rfl }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The Frobenius `x ↦ x ^ p` of a `k`-algebra. -/
def powHom (p : ℕ) [hp : Fact p.Prime] [CharP k p] (V : Type u) [CommRing V] [Algebra k V] :
    V →+* V where
  toFun x := x ^ p
  map_one' := one_pow p
  map_zero' := zero_pow hp.out.ne_zero
  map_mul' x y := mul_pow x y p
  map_add' x y := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out x y
    rw [hr, ← map_natCast (algebraMap k V) p, CharP.cast_eq_zero, map_zero, zero_mul, zero_mul,
      zero_mul, add_zero]

/-- An `R`-algebra with the structure map composed with an endomorphism of `R`. -/
@[instance_reducible]
def twist {R : Type u} [CommRing R] (φ : R →+* R) (S : Type u) [CommRing S] [Algebra R S] :
    Algebra R S :=
  ((algebraMap R S).comp φ).toAlgebra

/-- The reduction of a thickening, for the scalars `W(k)` and `k` acting through their Frobenius. -/
def twistedProj (T : Thickening p X) :
    @AlgHom (WittVector p k) T.sections T.residue _ _ _ (twist WittVector.frobenius T.sections)
      (@residueAlgebra p _ k _ T.residue _ (twist (_root_.frobenius k p) T.residue)) :=
  @AlgHom.mk _ _ _ _ _ _ (twist WittVector.frobenius T.sections)
    (@residueAlgebra p _ k _ T.residue _ (twist (_root_.frobenius k p) T.residue)) T.proj
    fun c => by
      change T.toPDThickening.θ (algebraMap (WittVector p k) T.sections (WittVector.frobenius c)) =
        algebraMap k T.residue (_root_.frobenius k p (WittVector.constantCoeff c))
      rw [AlgHom.commutes]
      change algebraMap k T.residue (WittVector.constantCoeff (WittVector.frobenius c)) = _
      congr 1
      exact WittVector.coeff_frobenius_charP p c 0

/-- The Frobenius of `X` sends an affine thickening `Spec V → Spec D` with the map `x : Spec V → X`
to the same thickening with the map `Frob ∘ x`, the scalars `W(k)` acting through `σ`. -/
def frobenius (T : Thickening p X) : Thickening p X where
  residue := T.residue
  commRing := T.commRing
  algebra := twist (_root_.frobenius k p) T.residue
  point :=
    letI := twist (_root_.frobenius k p) T.residue
    Over.homMk (Spec.map (CommRingCat.ofHom (powHom (k := k) p T.residue)) ≫ T.point.left) (by
      refine (Category.assoc _ _ _).trans ?_
      rw [left_comp_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      refine congrArg (fun r => Spec.map (CommRingCat.ofHom r)) (RingHom.ext fun c => ?_)
      exact (map_pow _ c p).symm)
  toPDThickening :=
    @Algebra.PDThickening.mk _ _ _ _ (_) _ _ (@Algebra.Thickening.mk _ _ _ _ (_) T.sections _
      (twist WittVector.frobenius T.sections) T.twistedProj) T.dpow (by
        refine ⟨T.toPDThickening.isPDThickening.1, fun a m h => ?_⟩
        change a * algebraMap (WittVector p k) T.sections (WittVector.frobenius p) ∈
          RingHom.ker T.proj at h
        change T.dpow m (a * algebraMap (WittVector p k) T.sections (WittVector.frobenius p)) =
          a ^ m * algebraMap (WittVector p k) T.sections
            (WittVector.frobenius (dividedPowers p k m p))
        rw [map_natCast] at h ⊢
        rw [frobenius_dividedPowers]
        exact T.toPDThickening.isPDThickening.2 a m h)
  isNilpotent := T.isNilpotent

/-- The map of functions, as a map of rings. -/
def sectionsHom {T T' : Thickening p X} (u : T ⟶ T') : T.sections →+* T'.sections :=
  (Hom.map u).toRingHom

/-- The map of functions on the schemes over `X`, as a map of rings. -/
def residueHom {T T' : Thickening p X} (u : T ⟶ T') : T.residue →+* T'.residue :=
  (Hom.residueMap u).toRingHom

theorem sectionsHom_algebraMap {T T' : Thickening p X} (u : T ⟶ T') (c : WittVector p k) :
    sectionsHom u (algebraMap _ T.sections c) = algebraMap _ T'.sections c :=
  (Hom.map u).commutes c

theorem residueHom_algebraMap {T T' : Thickening p X} (u : T ⟶ T') (c : k) :
    residueHom u (algebraMap _ T.residue c) = algebraMap _ T'.residue c :=
  (Hom.residueMap u).commutes c

/-- The morphism of thickenings `u`, between the images of its ends under Frobenius. -/
def frobeniusMap {T T' : Thickening p X} (u : T ⟶ T') : T.frobenius ⟶ T'.frobenius :=
  show Hom T.frobenius T'.frobenius from
  { map := { sectionsHom u with
      commutes' c := sectionsHom_algebraMap u (WittVector.frobenius c) }
    residueMap := { residueHom u with
      commutes' c := residueHom_algebraMap u (_root_.frobenius k p c) }
    comm := Hom.comm u
    isDPMorphism := Hom.isDPMorphism u
    point_comp := by
      have h : Spec.map (CommRingCat.ofHom (residueHom u)) ≫ T.point.left = T'.point.left :=
        Hom.point_comp u
      change Spec.map (CommRingCat.ofHom (residueHom u)) ≫ Spec.map _ ≫ T.point.left =
        Spec.map _ ≫ T'.point.left
      rw [← h, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg (fun r => Spec.map (CommRingCat.ofHom r) ≫ T.point.left)
        (RingHom.ext fun x => ?_)
      exact map_pow (residueHom u) x p }

section SquareZero

variable {V D V' D' : Type u} [CommRing V] [CommRing D] [CommRing V'] [CommRing D'] [Algebra k V]
  [Algebra k D] [Algebra k V'] [Algebra k D']

open scoped Classical in
/-- A square-zero extension `D → V` of `k`-algebras, for a map `x : Spec V → X`, as an affine
thickening of `X`: its divided powers of order at least two are zero. -/
def ofSquareZero (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k V))) ⟶ X)
    (θ : D →ₐ[k] V) (hθ : Function.Surjective θ) (h : RingHom.ker θ ^ 2 = 0) : Thickening p X where
  residue := V
  point := x
  toPDThickening :=
    { carrier := D
      θ := { θ with commutes' := fun c => θ.commutes (WittVector.constantCoeff c) }
      dpow := DividedPowers.OfSquareZero.dividedPowers h
      isPDThickening := by
        refine ⟨hθ, fun a m _ => ?_⟩
        rw [algebraMap_eq_zero p D (mem_span_singleton_self _), mul_zero]
        rcases eq_or_ne m 0 with rfl | hm
        · rw [DividedPowers.dpow_zero _ (zero_mem _), (dividedPowers p k).dpow_zero
            (mem_span_singleton_self _), map_one, pow_zero, one_mul]
        · rw [algebraMap_eq_zero p D ((dividedPowers p k).dpow_mem hm (mem_span_singleton_self _)),
            mul_zero]
          exact DividedPowers.dpow_eval_zero _ hm }
  isNilpotent := ⟨1, by
    rw [pow_one, ← map_natCast (algebraMap (WittVector p k) D)]
    exact algebraMap_eq_zero p D (mem_span_singleton_self _)⟩

open scoped Classical in
/-- The morphism of thickenings given by a morphism of square-zero extensions over `X`. -/
def homOfSquareZero {x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k V))) ⟶ X}
    {θ : D →ₐ[k] V} (hθ : Function.Surjective θ) (h : RingHom.ker θ ^ 2 = 0)
    {x' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k V'))) ⟶ X}
    {θ' : D' →ₐ[k] V'} (hθ' : Function.Surjective θ') (h' : RingHom.ker θ' ^ 2 = 0)
    (g : D →ₐ[k] D') (r : V →ₐ[k] V') (hgr : ∀ d, θ' (g d) = r (θ d))
    (hx : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ x.left = x'.left) :
    ofSquareZero (p := p) x θ hθ h ⟶ ofSquareZero x' θ' hθ' h' :=
  show Hom (ofSquareZero x θ hθ h) (ofSquareZero x' θ' hθ' h') from
  { map := { g with commutes' := fun c => g.commutes (WittVector.constantCoeff c) }
    residueMap := r
    comm := hgr
    isDPMorphism := by
      have hg (d : D) (hd : θ d = 0) : θ' (g d) = 0 := by rw [hgr, hd, map_zero]
      refine ⟨map_le_iff_le_comap.2 hg, fun {n} d hd => ?_⟩
      match n with
      | 0 =>
        rw [DividedPowers.dpow_zero _ hd, map_one]
        exact DividedPowers.dpow_zero _ (hg d hd)
      | 1 =>
        rw [DividedPowers.dpow_one _ hd]
        exact DividedPowers.dpow_one _ (hg d hd)
      | n + 2 =>
        refine (DividedPowers.OfSquareZero.dpow_of_two_le h' (Nat.le_add_left 2 n) _).trans ?_
        exact ((congrArg g (DividedPowers.OfSquareZero.dpow_of_two_le h (Nat.le_add_left 2 n)
          d)).trans (map_zero g)).symm
    point_comp := hx }

end SquareZero

end Thickening

open Thickening

/-- The one-cochains of the crystalline site with values in the structure sheaf: a function on `T'`
for each morphism of affine thickenings from `T'` to `T`. -/
abbrev Cochain : Type (u + 1) := (T T' : Thickening p X) → (T ⟶ T') → T'.sections

/-- The one-cocycles of the crystalline site with values in the structure sheaf. -/
def cocycles : Submodule (WittVector p k) (Cochain p X) where
  carrier := {f | ∀ (T T' T'' : Thickening p X) (u : T ⟶ T') (v : T' ⟶ T''),
    f T T'' (u ≫ v) = sectionsHom v (f T T' u) + f T' T'' v}
  add_mem' hf hg T T' T'' u v := by
    simp only [Pi.add_apply, hf T T' T'' u v, hg T T' T'' u v, map_add]; abel
  zero_mem' _ _ _ _ _ := by simp only [Pi.zero_apply, map_zero, add_zero]
  smul_mem' c f hf T T' T'' u v := by
    simp only [Pi.smul_apply, hf T T' T'' u v, Algebra.smul_def, map_mul, mul_add,
      sectionsHom_algebraMap]

/-- The coboundary `(g_T) ↦ (u^* g_T - g_{T'})`. -/
def coboundary : ((T : Thickening p X) → T.sections) →ₗ[WittVector p k] Cochain p X where
  toFun g T T' u := sectionsHom u (g T) - g T'
  map_add' g h := by ext; simp only [Pi.add_apply, map_add]; abel
  map_smul' c g := by
    ext
    simp only [Pi.smul_apply, Algebra.smul_def, map_mul, sectionsHom_algebraMap, RingHom.id_apply,
      mul_sub]

/-- The first crystalline cohomology `H¹_crys(X/W(k))`, computed by affine thickenings. -/
def CohomologyOne : Type (u + 1) :=
  cocycles p X ⧸ (LinearMap.range (coboundary p X)).submoduleOf (cocycles p X)

instance : AddCommGroup (CohomologyOne p X) := inferInstanceAs (AddCommGroup (_ ⧸ _))

instance : Module (WittVector p k) (CohomologyOne p X) :=
  inferInstanceAs (Module (WittVector p k) (_ ⧸ _))

/-- The class of a cocycle of the crystalline site. -/
def CohomologyOne.mk : cocycles p X →ₗ[WittVector p k] CohomologyOne p X :=
  Submodule.mkQ _

/-- The Frobenius of `X` acts on the cocycles of the crystalline site by pull-back. -/
def frobeniusCocycles :
    cocycles p X →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] cocycles p X where
  toFun f := ⟨fun T T' u => f.1 T.frobenius T'.frobenius (frobeniusMap u),
    fun _ _ _ u v => f.2 _ _ _ (frobeniusMap u) (frobeniusMap v)⟩
  map_add' _ _ := rfl
  map_smul' c _ := Subtype.ext <| funext fun _ => funext fun T' => funext fun _ =>
    (Algebra.smul_def (A := T'.frobenius.sections) c _).trans
      (Algebra.smul_def (A := T'.sections) (WittVector.frobenius c) _).symm

/-- The Frobenius of the first crystalline cohomology, induced by that of `X`. -/
def frobeniusOne : CohomologyOne p X →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)]
    CohomologyOne p X :=
  Submodule.mapQ _ _ (frobeniusCocycles p X) (by
    rintro ⟨_, _⟩ ⟨g, rfl⟩
    exact ⟨fun T => g T.frobenius, rfl⟩)

end ComplementaryLemmas.Crystalline

namespace ComplementaryLemmas.Crystalline

open AlgebraicGeometry AbelianScheme DeRham Thickening KaehlerDifferential

attribute [local instance] sectionsAlgebra

variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {X : Over (Spec (.of k))}

/-- The inclusion of an affine open subscheme. -/
def openPoint (U : X.left.affineOpens) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U.1)))) ⟶ X :=
  Over.homMk U.2.fromSpec (by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top (Spec (.of k))) U.2 le_top
    rw [IsAffineOpen.fromSpec_top] at h
    refine h.symm.trans ?_
    rw [Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl)

theorem ker_id_sq (S : Type u) [CommRing S] [Algebra k S] :
    RingHom.ker (AlgHom.id k S) ^ 2 = 0 := by
  rw [(RingHom.ker_eq_bot_iff_eq_zero _).2 fun _ => id, pow_two, Ideal.bot_mul]; rfl

/-- An affine open of `X`, as a thickening of itself. -/
def trivialThickening (U : X.left.affineOpens) : Thickening p X :=
  ofSquareZero (openPoint U) (AlgHom.id k Γ(X.left, U.1)) Function.surjective_id (ker_id_sq _)

/-- The restriction of functions from the first infinitesimal neighbourhood of the diagonal of
`Spec S` to the diagonal. -/
def toDiagonal (S : Type u) [CommRing S] [Algebra k S] :
    S ⊗[k] S ⧸ KaehlerDifferential.ideal k S ^ 2 →ₐ[k] S :=
  Ideal.Quotient.liftₐ _ (Algebra.TensorProduct.lmul' k) fun _ ha =>
    Ideal.pow_le_self two_ne_zero ha

theorem surjective_toDiagonal (S : Type u) [CommRing S] [Algebra k S] :
    Function.Surjective (toDiagonal (k := k) S) := fun s =>
  ⟨Ideal.Quotient.mk _ (s ⊗ₜ 1),
    (Algebra.TensorProduct.lmul'_apply_tmul (R := k) s 1).trans (mul_one s)⟩

theorem ker_toDiagonal_sq (S : Type u) [CommRing S] [Algebra k S] :
    RingHom.ker (toDiagonal (k := k) S) ^ 2 = 0 := by
  have h : RingHom.ker (toDiagonal (k := k) S) ≤
      (KaehlerDifferential.ideal k S).cotangentIdeal := by
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨x, hx, rfl⟩
  exact le_bot_iff.1 ((Ideal.pow_right_mono h 2).trans (Ideal.cotangentIdeal_square _).le)

/-- The first infinitesimal neighbourhood of the diagonal of an affine open of `X`. -/
def diagonalThickening (U : X.left.affineOpens) : Thickening p X :=
  ofSquareZero (openPoint U) (toDiagonal Γ(X.left, U.1)) (surjective_toDiagonal _)
    (ker_toDiagonal_sq _)

/-- The projection to an affine open of the first infinitesimal neighbourhood of its diagonal, given
by `g(s) = s ⊗ 1` or `g(s) = 1 ⊗ s`. -/
def projection (U : X.left.affineOpens)
    (g : Γ(X.left, U.1) →ₐ[k] Γ(X.left, U.1) ⊗[k] Γ(X.left, U.1))
    (hg : (Algebra.TensorProduct.lmul' k).comp g = AlgHom.id k _) :
    trivialThickening p U ⟶ diagonalThickening p U :=
  homOfSquareZero Function.surjective_id (ker_id_sq _) (surjective_toDiagonal _)
    (ker_toDiagonal_sq _) ((Ideal.Quotient.mkₐ k _).comp g) (AlgHom.id k _)
    (fun s => DFunLike.congr_fun hg s) (by
      change Spec.map (𝟙 (CommRingCat.of Γ(X.left, U.1))) ≫ _ = _
      rw [Spec.map_id]
      exact Category.id_comp _)

/-- The inclusion of a smaller affine open. -/
def restriction {U V : X.left.affineOpens} (h : V.1 ≤ U.1) :
    trivialThickening p U ⟶ trivialThickening p V :=
  homOfSquareZero Function.surjective_id (ker_id_sq _) Function.surjective_id (ker_id_sq _)
    (restrictSections X h) (restrictSections X h) (fun _ => rfl) (U.2.map_fromSpec V.2 _)

/-- A de Rham cocycle `((w_U), (f_UV))` is the value of a crystalline cocycle `f` if `w_U` is the
difference of the values of `f` at the two projections of the first infinitesimal neighbourhood of
the diagonal of `U`, and `f_UV` that of its values at the inclusions in `V` and `U`. -/
structure IsDeRhamValue (f : cocycles p X)
    (c : ((U : X.left.affineOpens) → Ω[Γ(X.left, U.1)⁄k]) ×
      ((U V : X.left.affineOpens) → Γ(X.left, U.1 ⊓ V.1))) : Prop where
  form (U : X.left.affineOpens) :
    (KaehlerDifferential.ideal k Γ(X.left, U.1)).cotangentToQuotientSquare (c.1 U) =
      f.1 _ _ (projection p U Algebra.TensorProduct.includeRight (by ext; simp)) -
        f.1 _ _ (projection p U Algebra.TensorProduct.includeLeft (by ext; simp))
  function (U V W : X.left.affineOpens) (hU : W.1 ≤ U.1) (hV : W.1 ≤ V.1) :
    restrictSections X (le_inf hU hV) (c.2 U V) =
      f.1 _ _ (restriction p hV) - f.1 _ _ (restriction p hU)

/-- A map `r` from the first crystalline to the first de Rham cohomology is the comparison map if it
sends the class of every cocycle to that of its de Rham value. -/
def IsComparison (r : CohomologyOne p X →
    DeRham.CohomologyOne X fun U : X.left.affineOpens => U.1) : Prop :=
  ∀ f : cocycles p X, ∃ c : LinearMap.ker (differentialOne X fun U : X.left.affineOpens => U.1),
    IsDeRhamValue p f c.1 ∧ r (CohomologyOne.mk p X f) = DeRham.CohomologyOne.mk X _ c

end ComplementaryLemmas.Crystalline
