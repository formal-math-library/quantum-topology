import Canon.Lemmas.TensorCat.Dual.DeligneProjective
import Canon.Lemmas.TensorCat.Dual.DeligneSimpleRetract

/-!
# Exact functors on a Deligne tensor product

Theorem 2.2.17 (6) of Douglas, Schommer-Pries and Snyder (p.42), after Deligne: over a perfect field
a functor of two variables which is exact in each of them induces an exact functor on the Deligne
tensor product.
-/

noncomputable section

namespace Checks.DeligneExact

open CategoryTheory Limits TensorCat
open scoped ZeroObject

universe w

section Abelian

variable {P : Type*} [Category* P] [Abelian P] {L : Type*} [Category* L] [Abelian L] (F : P ⥤ L)

/-- The functor `F` keeps all monomorphisms with cokernel `X`. -/
def IsFlatAt (X : P) : Prop :=
  ∀ ⦃A B : P⦄ (f : A ⟶ B) (g : B ⟶ X) (w : f ≫ g = 0),
    (ShortComplex.mk f g w).ShortExact → Mono (F.map f)

variable {F} [F.Additive]

/-- Elements of the kernel of the image of an epimorphism come from its kernel, after a cover. -/
theorem exists_refinement [PreservesFiniteColimits F] {K B C : P} {f : K ⟶ B} {g : B ⟶ C} [Epi g]
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) {Z : L} (z : Z ⟶ F.obj B)
    (hz : z ≫ F.map g = 0) :
    ∃ (Z' : L) (π : Z' ⟶ Z) (_ : Epi π) (y : Z' ⟶ F.obj K), π ≫ z = y ≫ F.map f :=
  (h.map_of_epi_of_preservesCokernel F ‹_› inferInstance).exact_up_to_refinements z hz

/-- For a right exact functor one projective presentation is enough. -/
theorem isFlatAt_of_projective [PreservesFiniteColimits F] {K Q X : P} [Projective Q] {i : K ⟶ Q}
    {q : Q ⟶ X} {w : i ≫ q = 0} (h : (ShortComplex.mk i q w).ShortExact) [Mono (F.map i)] :
    IsFlatAt F X := by
  intro A B f g w' h'
  have hq : Epi q := h.epi_g
  have hg : Epi g := h'.epi_g
  have hi : Mono i := h.mono_f
  have hf : Mono f := h'.mono_f
  let a : A ⟶ pullback g q := pullback.lift f 0 (by rw [w', zero_comp])
  let b : K ⟶ pullback g q := pullback.lift 0 i (by rw [w, zero_comp])
  have ha : a ≫ pullback.fst g q = f := pullback.lift_fst _ _ _
  have ha' : a ≫ pullback.snd g q = 0 := pullback.lift_snd _ _ _
  have hb : b ≫ pullback.fst g q = 0 := pullback.lift_fst _ _ _
  have hb' : b ≫ pullback.snd g q = i := pullback.lift_snd _ _ _
  -- the first inclusion splits
  have hsplit : Mono (F.map a) := by
    let s := Projective.factorThru (𝟙 Q) (pullback.snd g q)
    have hs : s ≫ pullback.snd g q = 𝟙 Q := Projective.factorThru_comp _ _
    let c : pullback g q ⟶ pullback g q := 𝟙 _ - pullback.snd g q ≫ s
    have hc : c ≫ pullback.snd g q = 0 := by simp [c, hs]
    obtain ⟨r, hr⟩ := h'.exact.lift' (c ≫ pullback.fst g q) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hc, zero_comp])
    have : IsSplitMono a := ⟨⟨r, by
      rw [← cancel_mono f, Category.assoc, show r ≫ f = c ≫ pullback.fst g q from hr]
      simp [c, ha, reassoc_of% ha']⟩⟩
    infer_instance
  have hex : (ShortComplex.mk b (pullback.fst g q) hb).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro Z x hx
    obtain ⟨y, hy⟩ := h.exact.lift' (x ≫ pullback.snd g q) (by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hx, zero_comp])
    refine ⟨Z, 𝟙 Z, inferInstance, y, ?_⟩
    rw [Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, hb, comp_zero, hx]
    · rw [Category.assoc, hb']
      exact hy.symm
  refine Preadditive.mono_of_cancel_zero _ fun {Z} z hz => ?_
  obtain ⟨Z', π, _, y, hy⟩ := exists_refinement hex (z ≫ F.map a) (by
    rw [Category.assoc, ← F.map_comp, ha, hz])
  have hy0 : y = 0 := by
    rw [← cancel_mono (F.map i), zero_comp, ← hb', F.map_comp, ← Category.assoc, ← hy,
      Category.assoc, Category.assoc, ← F.map_comp, ha', F.map_zero, comp_zero, comp_zero]
  rw [← cancel_mono (F.map a), ← cancel_epi π, hy, hy0, zero_comp, zero_comp, comp_zero]

omit [Abelian L] [F.Additive] in
/-- Flatness passes to retracts. -/
theorem IsFlatAt.of_retract {X Y : P} (h : IsFlatAt F Y) (i : X ⟶ Y) (r : Y ⟶ X)
    (hir : i ≫ r = 𝟙 X) : IsFlatAt F X := by
  intro A B f g w h'
  have hg : Epi g := h'.epi_g
  have hf : Mono f := h'.mono_f
  let a : A ⟶ pullback g r := pullback.lift f 0 (by rw [w, zero_comp])
  let b : B ⟶ pullback g r := pullback.lift (𝟙 B) (g ≫ i) (by
    rw [Category.id_comp, Category.assoc, hir, Category.comp_id])
  have ha : a ≫ pullback.fst g r = f := pullback.lift_fst _ _ _
  have ha' : a ≫ pullback.snd g r = 0 := pullback.lift_snd _ _ _
  have hb : b ≫ pullback.fst g r = 𝟙 B := pullback.lift_fst _ _ _
  have hb' : b ≫ pullback.snd g r = g ≫ i := pullback.lift_snd _ _ _
  have hab : f ≫ b = a := by
    apply pullback.hom_ext
    · rw [Category.assoc, hb, Category.comp_id, ha]
    · rw [Category.assoc, hb', ← Category.assoc, w, zero_comp, ha']
  have hm : Mono a := mono_of_mono_fac ha
  have := h a (pullback.snd g r) ha' (ShortComplex.ShortExact.mk' (by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro Z x hx
    obtain ⟨y, hy⟩ := h'.exact.lift' (x ≫ pullback.fst g r) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hx, zero_comp])
    refine ⟨Z, 𝟙 Z, inferInstance, y, ?_⟩
    rw [Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, ha]
      exact hy.symm
    · rw [Category.assoc, ha', comp_zero, hx]) hm inferInstance)
  rw [← hab, F.map_comp] at this
  exact mono_of_mono _ (F.map b)

omit [Abelian L] [F.Additive] in
/-- Flatness passes to extensions. -/
theorem IsFlatAt.of_shortExact {X X' X'' : P} {i : X' ⟶ X} {p : X ⟶ X''} {w : i ≫ p = 0}
    (h : (ShortComplex.mk i p w).ShortExact) (h' : IsFlatAt F X') (h'' : IsFlatAt F X'') :
    IsFlatAt F X := by
  intro A B f g w' hs
  have hp : Epi p := h.epi_g
  have hi : Mono i := h.mono_f
  have hg : Epi g := hs.epi_g
  have hf : Mono f := hs.mono_f
  let a : A ⟶ pullback g i := pullback.lift f 0 (by rw [w', zero_comp])
  have ha : a ≫ pullback.fst g i = f := pullback.lift_fst _ _ _
  have ha' : a ≫ pullback.snd g i = 0 := pullback.lift_snd _ _ _
  have hm : Mono a := mono_of_mono_fac ha
  have h1 := h' a (pullback.snd g i) ha' (ShortComplex.ShortExact.mk' (by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro Z x hx
    obtain ⟨y, hy⟩ := hs.exact.lift' (x ≫ pullback.fst g i) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hx, zero_comp])
    refine ⟨Z, 𝟙 Z, inferInstance, y, ?_⟩
    rw [Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, ha]
      exact hy.symm
    · rw [Category.assoc, ha', comp_zero, hx]) hm inferInstance)
  have h2 := h'' (pullback.fst g i) (g ≫ p) (by
    rw [← Category.assoc, pullback.condition, Category.assoc, w, comp_zero])
    (ShortComplex.ShortExact.mk' (by
      rw [ShortComplex.exact_iff_exact_up_to_refinements]
      intro Z x hx
      obtain ⟨y, hy⟩ := h.exact.lift' (x ≫ g) (by rw [Category.assoc]; exact hx)
      exact ⟨Z, 𝟙 Z, inferInstance, pullback.lift x y hy.symm, by
        rw [Category.id_comp]; exact (pullback.lift_fst _ _ _).symm⟩) inferInstance inferInstance)
  rw [← ha, F.map_comp]
  exact mono_comp _ _

/-- A right exact functor which keeps the kernels of two epimorphisms keeps the kernel of their
composite. -/
theorem mono_map_kernel_comp [PreservesFiniteColimits F] {A A' C C' D : P} {ν : A' ⟶ A} {g : A ⟶ C}
    {w : ν ≫ g = 0} (h : (ShortComplex.mk ν g w).ShortExact) {j : C' ⟶ C} {g' : C ⟶ D}
    {w' : j ≫ g' = 0} (h' : (ShortComplex.mk j g' w').ShortExact) [Mono (F.map ν)]
    [Mono (F.map j)] : Mono (F.map (kernel.ι (g ≫ g'))) := by
  have hj : Mono j := h'.mono_f
  have hν : Mono ν := h.mono_f
  have hg : Epi g := h.epi_g
  let ι := kernel.ι (g ≫ g')
  obtain ⟨r, hr⟩ := h'.exact.lift' (ι ≫ g) (by rw [Category.assoc]; exact kernel.condition _)
  replace hr : r ≫ j = ι ≫ g := hr
  let s : A' ⟶ kernel (g ≫ g') := kernel.lift _ ν (by rw [← Category.assoc, w, zero_comp])
  have hs : s ≫ ι = ν := kernel.lift_ι _ _ _
  have hsr : s ≫ r = 0 := by
    rw [← cancel_mono j, Category.assoc, hr, ← Category.assoc, hs, w, zero_comp]
  have hrepi : Epi r := by
    rw [epi_iff_surjective_up_to_refinements]
    intro Z x
    obtain ⟨Z', π, hπ, t, ht⟩ := surjective_up_to_refinements_of_epi g (x ≫ j)
    refine ⟨Z', π, hπ, kernel.lift _ t (by
      rw [← Category.assoc, ← ht, Category.assoc, Category.assoc, w', comp_zero, comp_zero]), ?_⟩
    rw [← cancel_mono j, Category.assoc, Category.assoc, hr]
    exact ht.trans (kernel.lift_ι_assoc _ _ _ _).symm
  have hex : (ShortComplex.mk s r hsr).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro Z x hx
    obtain ⟨y, hy⟩ := h.exact.lift' (x ≫ ι) (by
      show (x ≫ ι) ≫ g = 0
      rw [Category.assoc, ← hr, ← Category.assoc, hx, zero_comp])
    refine ⟨Z, 𝟙 Z, inferInstance, y, ?_⟩
    rw [Category.id_comp, ← cancel_mono ι, Category.assoc, hs]
    exact hy.symm
  refine Preadditive.mono_of_cancel_zero _ fun {Z} z hz => ?_
  obtain ⟨Z', π, _, y, hy⟩ := exists_refinement hex z (by
    rw [← cancel_mono (F.map j), Category.assoc, ← F.map_comp, hr, F.map_comp, ← Category.assoc, hz,
      zero_comp, zero_comp])
  have hy0 : y = 0 := by
    rw [← cancel_mono (F.map ν), zero_comp, ← hs, F.map_comp, ← Category.assoc, ← hy,
      Category.assoc, hz, comp_zero]
  rw [← cancel_epi π, hy, hy0, zero_comp, comp_zero]

/-- A bifunctor `T` which is exact in each variable, followed by a right exact functor such that the
composite is exact in each variable too: the functor is flat at all values of `T`. -/
theorem isFlatAt_obj_obj {M N : Type*} [Category* M] [Abelian M] [EnoughProjectives M]
    [Category* N] [Abelian N] [EnoughProjectives N] [PreservesFiniteColimits F] {T : M ⥤ N ⥤ P}
    [∀ m, (T.obj m).Additive] [∀ m, PreservesFiniteLimits (T.obj m)]
    [∀ m, PreservesFiniteColimits (T.obj m)] [∀ n, (T.flip.obj n).Additive]
    [∀ n, PreservesFiniteLimits (T.flip.obj n)] [∀ n, PreservesFiniteColimits (T.flip.obj n)]
    (hproj : ∀ m n, Projective m → Projective n → Projective ((T.obj m).obj n))
    [∀ m, PreservesFiniteLimits (T.obj m ⋙ F)] [∀ n, PreservesFiniteLimits (T.flip.obj n ⋙ F)]
    (m : M) (n : N) : IsFlatAt F ((T.obj m).obj n) := by
  let πm : Projective.over m ⟶ m := Projective.π m
  let πn : Projective.over n ⟶ n := Projective.π n
  have hm : (ShortComplex.mk (kernel.ι πm) πm (kernel.condition _)).ShortExact :=
    .mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  have hn : (ShortComplex.mk (kernel.ι πn) πn (kernel.condition _)).ShortExact :=
    .mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  have h1 : (ShortComplex.mk ((T.map (kernel.ι πm)).app (Projective.over n)) ((T.map πm).app _)
    _).ShortExact := hm.map_of_exact (T.flip.obj (Projective.over n))
  have h2 : (ShortComplex.mk ((T.obj m).map (kernel.ι πn)) ((T.obj m).map πn) _).ShortExact :=
    hn.map_of_exact (T.obj m)
  have hF1 : Mono (F.map ((T.map (kernel.ι πm)).app (Projective.over n))) :=
    inferInstanceAs (Mono ((T.flip.obj (Projective.over n) ⋙ F).map (kernel.ι πm)))
  have hF2 : Mono (F.map ((T.obj m).map (kernel.ι πn))) :=
    inferInstanceAs (Mono ((T.obj m ⋙ F).map (kernel.ι πn)))
  have := mono_map_kernel_comp (F := F) h1 h2
  have := h1.epi_g
  have := h2.epi_g
  have := hproj (Projective.over m) (Projective.over n) inferInstance inferInstance
  exact isFlatAt_of_projective (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel
    ((T.map πm).app (Projective.over n) ≫ (T.obj m).map πn)) inferInstance (epi_comp _ _))

end Abelian

variable {k : Type w} [Field k] {M N P : Type (w + 1)} [Category.{w} M] [Preadditive M]
  [Linear k M] [IsFiniteAbelian k M] [Category.{w} N] [Preadditive N] [Linear k N]
  [IsFiniteAbelian k N] [Category.{w} P] [Preadditive P] [Linear k P]

/-- **Theorem 2.2.17 (6).** Over a perfect field a functor of two variables which is exact in each
corresponds to an exact functor on the Deligne tensor product of finite linear categories. -/
theorem preservesFiniteLimits [PerfectField k] {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    {L : Type*} [Category* L] [Abelian L] {G : M ⥤ N ⥤ L} (h : ∀ m, PreservesFiniteLimits (G.obj m))
    (h' : ∀ n, PreservesFiniteLimits (G.flip.obj n)) (F : P ⥤ L) [F.Additive]
    [PreservesFiniteColimits F] (e : T ⋙ (Functor.whiskeringRight N P L).obj F ≅ G) :
    PreservesFiniteLimits F := by
  have hF (m : M) : PreservesFiniteLimits (T.obj m ⋙ F) :=
    preservesFiniteLimits_of_natIso (e.app m).symm
  have hF' (n : N) : PreservesFiniteLimits (T.flip.obj n ⋙ F) := by
    have e' : G.flip.obj n ≅ T.flip.obj n ⋙ F := (((flipFunctor M N L).mapIso e).app n).symm
    exact preservesFiniteLimits_of_natIso e'
  have hb := hT.isRightExactBilinear
  have hP := hT.isFiniteAbelian
  have hsimple := hT.exists_retract_of_simple
  have hproj := fun m n => hT.projective_obj_obj (m := m) (n := n)
  have h1 := hT.preservesFiniteLimits_obj
  have h2 := hT.preservesFiniteLimits_flip_obj
  have hlen : ∀ p : P, HasFiniteLength p := IsLocallyFinite.hasFiniteLength k
  have hM : EnoughProjectives M := IsFiniteAbelian.enoughProjectives k
  have hN : EnoughProjectives N := IsFiniteAbelian.enoughProjectives k
  have hT' := hT.abelian
  clear hT
  obtain ⟨aM, rfl⟩ := IsLocallyFinite.abelian (C := M) k
  obtain ⟨aN, rfl⟩ := IsLocallyFinite.abelian (C := N) k
  obtain ⟨aP, rfl⟩ := hT'
  have := fun m => (hb.1 m).1
  have := fun m => (hb.1 m).2.2
  have := fun n => (hb.2 n).1
  have := fun n => (hb.2 n).2.2
  have hflat : ∀ m n, IsFlatAt F ((T.obj m).obj n) := isFlatAt_obj_obj fun m n => hproj m n
  have hall : ∀ p : P, IsFlatAt F p := by
    intro p
    induction hlen p with
    | zero X hX => exact (hflat 0 0).of_retract 0 0 (hX.eq_of_src _ _)
    | step i p w hi hp _ hZ ih =>
      obtain ⟨m, n, s, r, hsr⟩ := hsimple _ hZ
      refine ih.of_shortExact (w := w) ?_ ((hflat m n).of_retract s r hsr)
      exact .mk' (ShortComplex.exact_of_g_is_cokernel _ hp.some) hi
        (Cofork.IsColimit.epi hp.some)
  have : F.PreservesMonomorphisms := ⟨fun f _ => hall _ f (cokernel.π f) (cokernel.condition f)
    (.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance)⟩
  exact preservesFiniteLimits_of_preservesMonomorphisms ⟨_, rfl⟩ ⟨_, rfl⟩ F

end Checks.DeligneExact
