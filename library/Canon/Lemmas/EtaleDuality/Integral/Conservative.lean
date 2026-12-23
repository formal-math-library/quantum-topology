import Canon.Lemmas.ComplementaryLemmas.EtalePush.OpenCovers
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Partition
import Canon.Lemmas.EtaleDuality.Integral.Exact
import Canon.Lemmas.EtaleDuality.Noetherian.VanishingLocus
import Canon.Lemmas.StatementNotions.GromovWitten.EtaleCharts

/-!
# The direct image along a finite morphism detects isomorphisms

Let `f : Z ⟶ Y` be finite. Every étale neighbourhood of a point of `Z` contains, étale locally on
`Y`, an open and closed part of `Z`. So a section of an étale sheaf on `Z` comes, locally, from a
section of the direct image.

## Main results

* `EtaleDuality.EtaleSheaf.isZero_of_isZero_push`: a sheaf is zero if its direct image is.
* The functor `EtaleDuality.EtaleSheaf.push κ f` reflects isomorphisms.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme ComplementaryLemmas

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace EtaleDuality

/-- An exact functor that detects zero detects isomorphisms. -/
theorem reflectsIsomorphisms_of_isZero {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ X, IsZero (F.obj X) → IsZero X) : F.ReflectsIsomorphisms where
  reflects f _ := by
    have := Preadditive.mono_of_isZero_kernel f
      (h _ ((isZero_kernel_of_mono (F.map f)).of_iso (PreservesKernel.iso F f)))
    have := Preadditive.epi_of_isZero_cokernel f
      (h _ ((isZero_cokernel_of_epi (F.map f)).of_iso (PreservesCokernel.iso F f)))
    exact isIso_of_mono_of_epi f

variable {κ : Type u} [CommRing κ] {Y Z : Scheme.{u}}

namespace EtaleSheaf

/-- Sections of an étale sheaf on the members of a cover by disjoint open subschemes come from one
section. -/
theorem exists_glue_of_disjoint {F : EtaleSheaf κ Y} {U : Y.Etale} {ι : Type u}
    {W : ι → U.left.Opens} (hW : ⨆ i, W i = ⊤) (hd : Pairwise (Function.onFun Disjoint W))
    (s : ∀ i, F.obj.obj (op (etaleOpen U (W i)))) :
    ∃ t : F.obj.obj (op U), ∀ i, F.obj.map (etaleOpen.ι U (W i)).op t = s i := by
  have hF := (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose Y.smallEtaleTopology
    (forget (ModuleCat.{u} κ))).obj F).2 _ (ofArrows_etaleOpen_mem hW)
  obtain ⟨t, ht, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    ((Presieve.isSheafFor_iff_generate _).2 hF) s fun i j V gi gj hg ↦ by
      have hg' := congrArg (·.left) hg
      obtain rfl | hij := eq_or_ne i j
      · have : gi = gj := MorphismProperty.Over.Hom.ext ((cancel_mono (W i).ι).1 hg')
        rw [this]
      · have hV (v : V.left) : False := by
          have hv : (gi.left v).1 = (gj.left v).1 := congrArg (fun k ↦ k v) hg'
          exact Set.disjoint_left.1 (TopologicalSpace.Opens.coe_disjoint.2 (hd hij)) (gi.left v).2
            (hv ▸ (gj.left v).2)
        have h (t : F.obj.obj (op V)) : t = 0 := eq_zero_of_forall_mem fun v ↦ (hV v).elim
        exact (h (F.obj.map gi.op (s i))).trans (h (F.obj.map gj.op (s j))).symm
  exact ⟨t, ht⟩

variable (f : Z ⟶ Y) [IsFinite f]

/-- An étale sheaf is zero if its direct image along a finite morphism is. -/
theorem isZero_of_isZero_push {F : EtaleSheaf κ Z} (hF : IsZero ((push κ f).obj F)) :
    IsZero F := by
  have hF' (V : Y.Etale) (t : F.obj.obj (op (f.etaleBaseChange.obj V))) : t = 0 :=
    have : Subsingleton (F.obj.obj (op (f.etaleBaseChange.obj V))) :=
      ModuleCat.subsingleton_of_isZero
        (((sheafSections Y.smallEtaleTopology (ModuleCat.{u} κ)).obj (op V)).map_isZero hF)
    Subsingleton.elim t 0
  suffices h : ∀ (U : Z.Etale) (t : F.obj.obj (op U)) (u : U.left), u ∈ vanishingLocus t by
    refine .of_full_of_faithful_of_isZero (sheafToPresheaf _ _) _ (Functor.isZero _ fun U ↦ ?_)
    have : Subsingleton (F.obj.obj U) := ⟨fun a b ↦ sub_eq_zero.1 (eq_zero_of_forall_mem (h _ _))⟩
    exact ModuleCat.isZero_of_subsingleton (F.obj.obj U)
  intro U t u
  let p : U.left ⟶ Z := U.hom
  have : Etale p := U.prop
  have := StatementNotions.GromovWitten.locallyQuasiFinite_of_etale p
  let z : Z := p u
  -- an open neighbourhood of `u` in which `u` is the only point over `z`
  obtain ⟨O, hO, huO⟩ : ∃ O : U.left.Opens, u ∈ O ∧ ∀ u' ∈ O, p u' = z → u' = u := by
    have := isDiscrete_iff_discreteTopology.1 (p.isDiscrete_preimage_singleton z)
    obtain ⟨O, hO, h⟩ := isOpen_induced_iff.1 (isOpen_discrete ({⟨u, rfl⟩} : Set ↥(p ⁻¹' {z})))
    refine ⟨⟨O, hO⟩, ?_, fun u' hu' h' ↦ ?_⟩
    · exact (h.symm ▸ rfl : (⟨u, rfl⟩ : ↥(p ⁻¹' {z})) ∈ Subtype.val ⁻¹' O)
    · have : (⟨u', h'⟩ : ↥(p ⁻¹' {z})) ∈ Subtype.val ⁻¹' O := hu'
      rw [h] at this
      exact congrArg Subtype.val this
  -- the part of `Y` over which `O` covers the closure of `z`
  let N : Set Z := closure {z} \ (p '' (O : Set U.left))
  have hN : IsClosed N := isClosed_closure.sdiff (p.isOpenMap _ O.2)
  let V₀ : Y.Opens := ⟨(f '' N)ᶜ, (f.isClosedMap _ hN).isOpen_compl⟩
  have hz : f z ∈ V₀ := by
    rintro ⟨n, ⟨hn, hn'⟩, hfn⟩
    have := isDiscrete_iff_discreteTopology.1 (f.isDiscrete_preimage_singleton (f z))
    have hsp : (⟨z, rfl⟩ : ↥(f ⁻¹' {f z})) ⤳ ⟨n, hfn⟩ :=
      (subtype_specializes_iff _ _).2 (specializes_iff_mem_closure.2 hn)
    exact hn' ⟨u, hO, congrArg Subtype.val hsp.eq⟩
  let V : Y.Etale := Etale.mk V₀.ι
  let B : Z.Etale := f.etaleBaseChange.obj V
  let b : B.left ⟶ Z := B.hom
  let R : Sieve B :=
    { arrows A g := Nonempty (A ⟶ openSubscheme U O) ∨ z ∉ Set.range A.hom
      downward_closed {A A' g} hg h := by
        refine hg.imp (fun ⟨k⟩ ↦ ⟨h ≫ k⟩) fun hz ⟨a, ha⟩ ↦ hz ⟨h.left a, ?_⟩
        rw [← ha, ← MorphismProperty.Over.w h]
        rfl }
  have hR : R ∈ Z.smallEtaleTopology _ := (mem_smallEtaleTopology_iff _).2 fun (x : B.left) ↦ by
    by_cases hx : b x ∈ closure {z}
    · have hx' : b x ∈ p '' (O : Set U.left) := by
        by_contra h
        have w : pullback.fst V₀.ι f ≫ V₀.ι = pullback.snd V₀.ι f ≫ f := pullback.condition
        exact (pullback.fst V₀.ι f x).2 ⟨b x, ⟨hx, h⟩, congr($w.symm x)⟩
      obtain ⟨y, hy, hyx⟩ := hx'
      have hb : Etale b := B.prop
      obtain ⟨a, ha, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := b) (g := O.ι ≫ p) x
        ⟨y, hy⟩ hyx.symm
      exact ⟨Etale.mk (pullback.fst b (O.ι ≫ p) ≫ b),
        MorphismProperty.Over.homMk (pullback.fst b (O.ι ≫ p)) rfl,
        .inl ⟨MorphismProperty.Over.homMk (pullback.snd b (O.ι ≫ p)) pullback.condition.symm⟩,
        a, ha⟩
    · refine ⟨openSubscheme B ⟨b ⁻¹' (closure {z})ᶜ, isClosed_closure.isOpen_compl.preimage
        b.continuous⟩, openInclusion B _, .inr ?_, ⟨x, hx⟩, rfl⟩
      rintro ⟨c, hc⟩
      have hc' : b c.1 ∈ closure {z} := subset_closure hc
      exact c.2 hc'
  obtain ⟨V', e, ι, _, W, ⟨v, hv⟩, hW, hd, hWR⟩ := exists_partition f V hR ⟨f z, hz⟩
  -- the section `t` on the parts that lie over `O`, and zero on the other parts
  classical
  obtain ⟨r, hr⟩ := exists_glue_of_disjoint (F := F) hW hd fun i ↦
    if h : Nonempty (etaleOpen _ (W i) ⟶ openSubscheme U O) then
      F.obj.map (h.some ≫ openInclusion U O).op t else 0
  rw [hF' V' r] at hr
  have hvz : V'.hom v = f z := by
    have w : e.left ≫ V.hom = V'.hom := MorphismProperty.Over.w e
    have : V'.hom v = V₀.ι (e.left v) := congr($w.symm v)
    rw [this, hv]
    rfl
  obtain ⟨q, hq, hqz⟩ := Scheme.Pullback.exists_preimage_pullback (f := V'.hom) (g := f) v z hvz
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hW.ge (Set.mem_univ q))
  have h : Nonempty (etaleOpen _ (W i) ⟶ openSubscheme U O) :=
    (hWR i).resolve_right (not_not.2 ⟨⟨q, hi⟩, hqz⟩)
  have h₀ := hr i
  rw [dif_pos h, map_zero] at h₀
  refine ⟨_, h.some ≫ openInclusion U O, h₀.symm, ⟨q, hi⟩, huO _ (h.some.left ⟨q, hi⟩).2 ?_⟩
  exact congr($(MorphismProperty.Over.w (h.some ≫ openInclusion U O)) ⟨q, hi⟩).trans hqz

/-- The direct image along a finite morphism detects isomorphisms. -/
instance : (push κ f).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_isZero _ fun _ ↦ isZero_of_isZero_push f

end EtaleSheaf

end EtaleDuality
