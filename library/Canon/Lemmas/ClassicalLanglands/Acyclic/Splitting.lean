import Canon.Lemmas.ClassicalLanglands.Acyclic.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Sheaves splitting over basic opens

Injective sheaves of modules have surjective restriction maps, so they split over basic opens.
So do sheaves whose sections on basic opens are the localisations of a module over the ring,
such as quasi-coherent sheaves and their finite sums. The property passes to products of two and
to isomorphic sheaves.

## Main results

* `TopCat.Sheaf.resSection_surjective_of_injective`: injective sheaves are flasque.
* `TopCat.Sheaf.splitsOnBasicOpens_of_injective`
* `TopCat.Sheaf.splitsOnBasicOpens_of_isLocalizedModule`
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace PrimeSpectrum Limits

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {k : Type u} [Ring k]

/-- The presheaf of free modules on the maps into an open. -/
abbrev freePresheaf (k : Type u) [Ring k] (U : Opens X) : TopCat.Presheaf (ModuleCat.{u} k) X :=
  yoneda.obj U ⋙ ModuleCat.free k

/-- The free functor sends a generator to the generator of its image. -/
theorem free_map_freeMk {α β : Type u} (f : α ⟶ β) (x : α) :
    (ModuleCat.free k).map f (ModuleCat.freeMk x) = ModuleCat.freeMk (f x) :=
  Finsupp.mapDomain_single

/-- The map from the free presheaf of an open given by a section. -/
def freePresheafDesc (F : TopCat.Presheaf (ModuleCat.{u} k) X) {V : Opens X}
    (s : F.obj (op V)) : freePresheaf k V ⟶ F where
  app W := ModuleCat.freeDesc (TypeCat.ofHom fun g : W.unop ⟶ V => F.map g.op s)
  naturality W W' h := by
    refine ModuleCat.free_hom_ext fun g => ?_
    refine ((congrArg _ (free_map_freeMk (k := k) ((yoneda.obj V).map h) g)).trans
      (ModuleCat.freeDesc_apply _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (F.map h) (ModuleCat.freeDesc_apply _ g)).symm
    exact ConcreteCategory.congr_hom (F.map_comp g.op h) s

/-- An injective sheaf of modules has surjective restriction maps. -/
theorem resSection_surjective_of_injective (F : TopCat.Sheaf (ModuleCat.{u} k) X)
    [hF : Injective F] {U V : Opens X} (h : V ≤ U) : Function.Surjective (F.resSection h) := by
  intro s
  let i : freePresheaf k V ⟶ freePresheaf k U :=
    Functor.whiskerRight (yoneda.map (homOfLE h)) (ModuleCat.free k)
  have : Mono i := by
    have : ∀ W, Mono (i.app W) := fun W => by
      rw [ModuleCat.mono_iff_injective]
      exact Finsupp.mapDomain_injective fun (a b : W.unop ⟶ V) _ => Subsingleton.elim a b
    exact NatTrans.mono_of_mono_app i
  let G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) := F
  have : Injective G := hF
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{u} k)
  let a := (adj.homEquiv (freePresheaf k V) G).symm (freePresheafDesc G.obj s)
  let b := Injective.factorThru a ((presheafToSheaf _ _).map i)
  have hb : i ≫ adj.homEquiv _ G b = freePresheafDesc G.obj s := by
    rw [← adj.homEquiv_naturality_left, Injective.comp_factorThru, Equiv.apply_symm_apply]
  let ψ : freePresheaf k U ⟶ F.obj := adj.homEquiv _ G b
  have hψ : i ≫ ψ = freePresheafDesc F.obj s := hb
  refine ⟨ψ.app (op U) (ModuleCat.freeMk (𝟙 U)), ?_⟩
  calc F.resSection h (ψ.app (op U) (ModuleCat.freeMk (𝟙 U)))
      = ψ.app (op V) ((freePresheaf k U).map (homOfLE h).op (ModuleCat.freeMk (𝟙 U))) :=
        (ConcreteCategory.congr_hom (ψ.naturality (homOfLE h).op) _).symm
    _ = ψ.app (op V) (i.app (op V) (ModuleCat.freeMk (𝟙 V))) := by
        refine congrArg _ ((free_map_freeMk (k := k) _ _).trans ?_)
        refine Eq.trans ?_ (free_map_freeMk (k := k) _ _).symm
        exact congrArg _ (Subsingleton.elim (α := V ⟶ U) _ _)
    _ = s := by
        refine (ConcreteCategory.congr_hom (congr_app hψ (op V)) _).trans ?_
        refine (ModuleCat.freeDesc_apply _ _).trans ?_
        exact ConcreteCategory.congr_hom (F.obj.map_id (op V)) s

variable {R : Type u} [CommRing R]

/-- A sheaf with surjective restrictions splits over basic opens. -/
theorem splitsOnBasicOpens_of_surjective (F : TopCat.Sheaf (ModuleCat.{u} k)
      (TopCat.of (PrimeSpectrum R)))
    (hF : ∀ {U V : Opens (PrimeSpectrum R)} (h : V ≤ U), Function.Surjective (F.resSection h)) :
    SplitsOnBasicOpens F := fun a b _ _ s => by
  obtain ⟨x, hx⟩ := hF (basicOpen_mul_le_left a b) s
  exact ⟨x, 0, by rw [hx, map_zero, sub_zero]⟩

/-- An injective sheaf splits over basic opens. -/
theorem splitsOnBasicOpens_of_injective (F : TopCat.Sheaf (ModuleCat.{u} k)
      (TopCat.of (PrimeSpectrum R))) [Injective F] :
    SplitsOnBasicOpens F :=
  splitsOnBasicOpens_of_surjective F (resSection_surjective_of_injective F)

/-- A sum of two sheaves splitting over basic opens splits over them. -/
theorem SplitsOnBasicOpens.of_add {F G H : TopCat.Sheaf (ModuleCat.{u} k)
      (TopCat.of (PrimeSpectrum R))} (hF : SplitsOnBasicOpens F) (hG : SplitsOnBasicOpens G)
    (p : H ⟶ F) (q : H ⟶ G) (i : F ⟶ H) (j : G ⟶ H) (h : p ≫ i + q ≫ j = 𝟙 H) :
    SplitsOnBasicOpens H := fun a b c hab s => by
  obtain ⟨x, y, hxy⟩ := hF a b c hab (p.hom.app _ s)
  obtain ⟨x', y', hxy'⟩ := hG a b c hab (q.hom.app _ s)
  refine ⟨i.hom.app _ x + j.hom.app _ x', i.hom.app _ y + j.hom.app _ y', ?_⟩
  rw [map_add, map_add, ← app_resSection, ← app_resSection, ← app_resSection, ← app_resSection,
    add_sub_add_comm, ← map_sub, ← map_sub, hxy, hxy']
  exact ConcreteCategory.congr_hom (congr_app (congrArg (·.hom) h) _) s

/-- The property passes to retracts, in particular to isomorphic sheaves. -/
theorem SplitsOnBasicOpens.of_retract {F H : TopCat.Sheaf (ModuleCat.{u} k)
      (TopCat.of (PrimeSpectrum R))} (hF : SplitsOnBasicOpens F)
    (p : H ⟶ F) (i : F ⟶ H) (h : p ≫ i = 𝟙 H) : SplitsOnBasicOpens H :=
  hF.of_add hF p p i 0 (by rw [comp_zero, add_zero, h])

/-- A zero sheaf splits over basic opens. -/
theorem splitsOnBasicOpens_of_isZero {F : TopCat.Sheaf (ModuleCat.{u} k)
      (TopCat.of (PrimeSpectrum R))} (hF : IsZero F) : SplitsOnBasicOpens F :=
  fun a b _ _ s => ⟨0, 0, by
    have hz : IsZero (F.obj.obj (op (basicOpen (a * b)))) :=
      ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (basicOpen (a * b)))).map_isZero hF :)
    have := ModuleCat.subsingleton_of_isZero hz
    exact Subsingleton.elim _ _⟩

/-- An element dividing a power of `f` acts bijectively on a localisation at the powers of `f`. -/
theorem smul_bijective_of_basicOpen_le {f c : R} (h : basicOpen f ≤ basicOpen c)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) [IsLocalizedModule (Submonoid.powers f) g] :
    Function.Bijective fun x : N => c • x := by
  obtain ⟨q, hq⟩ := (basicOpen_le_basicOpen_iff f c).1 h
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hq
  have hu := IsLocalizedModule.map_units g (⟨f ^ q, q, rfl⟩ : Submonoid.powers f)
  simp only [← hw, map_mul] at hu
  have := (Commute.isUnit_mul_iff (by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm])).1 hu |>.2
  exact (Module.End.isUnit_iff _).1 this

/-- A sheaf whose sections on basic opens are the localisations of a module splits over basic
opens. -/
theorem splitsOnBasicOpens_of_isLocalizedModule
    (F : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (PrimeSpectrum R)))
    (M : Type u) [AddCommGroup M] [Module R M]
    (P : (Opens (PrimeSpectrum R))ᵒᵖ ⥤ ModuleCat.{u} R)
    (e : ∀ U, P.obj U ≃+ F.obj.obj U)
    (he : ∀ {U V : (Opens (PrimeSpectrum R))ᵒᵖ} (i : U ⟶ V) (x : P.obj U),
      e V (P.map i x) = F.obj.map i (e U x))
    (loc : ∀ f : R, M →ₗ[R] P.obj (op (basicOpen f)))
    (hloc : ∀ f, IsLocalizedModule (Submonoid.powers f) (loc f))
    (hres : ∀ {f g : R} (h : basicOpen g ≤ basicOpen f) (m : M),
      P.map (homOfLE h).op (loc f m) = loc g m) :
    SplitsOnBasicOpens F := by
  intro a b c hab s
  obtain ⟨s, rfl⟩ := (e _).surjective s
  have := hloc
  obtain ⟨⟨m, ⟨_, n, rfl⟩⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers (a * b)) (loc (a * b)) s
  have hac : basicOpen a ≤ basicOpen c := hab ▸ le_sup_left
  have hbc : basicOpen b ≤ basicOpen c := hab ▸ le_sup_right
  obtain ⟨p, hp⟩ : c ∈ (Ideal.span {a ^ n, b ^ n} : Ideal R).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hJ, hprime⟩
    by_contra hc
    rcases hab.ge (show (⟨J, hprime⟩ : PrimeSpectrum R) ∈ basicOpen c from hc) with h | h
    · exact h (hprime.mem_of_pow_mem n (hJ (Ideal.subset_span (Set.mem_insert _ _))))
    · exact h (hprime.mem_of_pow_mem n (hJ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hp
  have hca : basicOpen a ≤ basicOpen (a ^ n * c ^ p) := fun q hq =>
    q.isPrime.mul_notMem (mt (q.isPrime.mem_of_pow_mem n) hq)
      (mt (q.isPrime.mem_of_pow_mem p) (hac hq))
  have hcb : basicOpen b ≤ basicOpen (b ^ n * c ^ p) := fun q hq =>
    q.isPrime.mul_notMem (mt (q.isPrime.mem_of_pow_mem n) hq)
      (mt (q.isPrime.mem_of_pow_mem p) (hbc hq))
  obtain ⟨x, hx⟩ := (smul_bijective_of_basicOpen_le hca (loc a)).2 (loc a (v • m))
  obtain ⟨y, hy⟩ := (smul_bijective_of_basicOpen_le hcb (loc b)).2 (loc b (-u • m))
  refine ⟨e _ x, e _ y, ?_⟩
  rw [show F.resSection _ (e _ x) = e _ (P.map (homOfLE (basicOpen_mul_le_left a b)).op x) from
      (he _ x).symm, show F.resSection _ (e _ y) = e _ (P.map (homOfLE
      (basicOpen_mul_le_right a b)).op y) from (he _ y).symm, ← map_sub]
  congr 1
  have hx' := congrArg (P.map (homOfLE (basicOpen_mul_le_left a b)).op).hom hx
  have hy' := congrArg (P.map (homOfLE (basicOpen_mul_le_right a b)).op).hom hy
  simp only [map_smul, hres] at hx' hy'
  set x' := P.map (homOfLE (basicOpen_mul_le_left a b)).op x
  set y' := P.map (homOfLE (basicOpen_mul_le_right a b)).op y
  have hm' : loc (a * b) m = (a * b) ^ n • s := hm.symm
  rw [hm'] at hx' hy'
  refine (smul_bijective_of_basicOpen_le (f := a * b) (c := (a * b) ^ n * c ^ p)
    (fun q hq => q.isPrime.mul_notMem (mt (q.isPrime.mem_of_pow_mem n) hq)
      (mt (q.isPrime.mem_of_pow_mem p) (hac (basicOpen_mul_le_left a b hq)))) (loc (a * b))).1 ?_
  show ((a * b) ^ n * c ^ p) • (x' - y') = ((a * b) ^ n * c ^ p) • s
  rw [smul_sub, mul_pow, show a ^ n * b ^ n * c ^ p = b ^ n * (a ^ n * c ^ p) by ring, mul_smul,
    hx', show b ^ n * (a ^ n * c ^ p) = a ^ n * (b ^ n * c ^ p) by ring, mul_smul, hy', mul_pow]
  simp only [smul_smul, ← sub_smul]
  congr 1
  rw [← huv]
  ring

end TopCat.Sheaf
