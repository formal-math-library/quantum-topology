import Canon.Lemmas.Bordism.HaloedIsomorphism
import Canon.Lemmas.Manifold.EmbeddingImage

/-!
# Recognising disjoint unions of haloed manifolds

## Main results

* `HaloCat.exists_iso_sum`: a haloed manifold covered by disjoint images of two others is their
  disjoint union.
* `HaloCat.exists_iso_iff`: two isomorphisms combine in exactly one way to one of disjoint unions.
-/

open CategoryTheory Set Topology Manifold Module TopologicalSpace SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

/-- Germs that commute have partial maps that do. -/
theorem eventually_of_germChainEq {X Y Y₁ Y₂ : SmoothManifoldCat} {k k₁ k₂ : ℕ}
    {h : X.CoorientedHalation k} {h₁ : Y₁.CoorientedHalation k₁} {h₂ : Y₂.CoorientedHalation k₂}
    {a : X.M → Y₁.M} {b : X.M → Y₂.M} {c : Y₁.M → Y.M} {d : Y₂.M → Y.M}
    {ψ : h.Germ h₁.Y (h₁.emb.toFun ∘ a)} {χ : h₁.Germ Y c} {ψ' : h.Germ h₂.Y (h₂.emb.toFun ∘ b)}
    {χ' : h₂.Germ Y d} (he : GermChainEq (range h.emb.toFun) ψ.toEmb.toFun χ.toEmb.toFun
      ψ'.toEmb.toFun (Subtype.val : (⊤ : Opens h₂.Y.M) → h₂.Y.M) χ'.toEmb.toFun) (x : X.M) :
    ∀ᶠ y in 𝓝 (h.emb.toFun x),
      germMap χ (germMap ψ (some y)) = germMap χ' (germMap ψ' (some y)) := by
  obtain ⟨O, hO, he⟩ := he
  filter_upwards [mem_nhdsSet_iff_forall.1 hO _ ⟨x, rfl⟩, eventually_mem_nbhd ψ.nbhd x,
    eventually_mem_nbhd ψ'.nbhd x, eventually_toEmb ψ (eventually_mem_nbhd χ.nbhd (a x)),
    eventually_toEmb ψ' (eventually_mem_nbhd χ'.nbhd (b x))] with y hy h₁ h₂ h₃ h₄
  rw [germMap_some ψ h₁, germMap_some ψ' h₂, germMap_some χ (h₃ h₁), germMap_some χ' (h₄ h₂),
    he y hy h₁ (h₃ h₁) h₂ trivial (h₄ h₂)]

namespace HaloCat

variable {n : ℕ} {A B C D : HaloCat n}

/-- Maps of haloed manifolds commute if their representatives do. -/
theorem Represents.eq_of_commutes {φ : A.X.M → B.X.M} {ψ : B.X.M → D.X.M} {φ' : A.X.M → C.X.M}
    {ψ' : C.X.M → D.X.M} {H : A.halo.Hom B.halo φ} {K : B.halo.Hom D.halo ψ}
    {H' : A.halo.Hom C.halo φ'} {K' : C.halo.Hom D.halo ψ'} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C}
    {g' : C ⟶ D} (hf : Represents H f) (hg : Represents K g) (hf' : Represents H' f')
    (hg' : Represents K' g') (e : H.Commutes K H' K') : f ≫ g = f' ≫ g' := by
  obtain ⟨F, rfl, rfl, hl, ht⟩ := hf
  obtain ⟨G, rfl, rfl, hl₁, ht₁⟩ := hg
  obtain ⟨F', rfl, rfl, hl', ht'⟩ := hf'
  obtain ⟨G', rfl, rfl, hl₁', ht₁'⟩ := hg'
  refine Quotient.sound ⟨e.1, fun x => ?_, fun x => ?_⟩
  · filter_upwards [eventually_germMap_comp (F.isHaloMapAt_low x) (hl x) (hl₁ _),
      eventually_germMap_comp (F'.isHaloMapAt_low x) (hl' x) (hl₁' _),
      eventually_of_germChainEq e.2.1 x] with y h₁ h₂ h₃
    exact h₁.trans (h₃.trans h₂.symm)
  · filter_upwards [eventually_germMap_comp (F.isHaloMapAt_top x) (ht x) (ht₁ _),
      eventually_germMap_comp (F'.isHaloMapAt_top x) (ht' x) (ht₁' _),
      eventually_of_germChainEq e.2.2 x] with y h₁ h₂ h₃
    exact h₁.trans (h₃.trans h₂.symm)

/-- A haloed manifold covered by disjoint images of two others is their disjoint union. -/
theorem exists_iso_sum {i : A.X.M → C.X.M} {j : B.X.M → C.X.M}
    (hi : IsSmoothEmbedding A.X.I C.X.I ∞ i) (hj : IsSmoothEmbedding B.X.I C.X.I ∞ j)
    (hc : IsCompl (range i) (range j)) {H : A.halo.Hom C.halo i} {K : B.halo.Hom C.halo j}
    (hH : H.PreservesCoorientation) (hK : K.PreservesCoorientation) :
    ∃ e : sum A B ≅ C, Represents H (inl A B ≫ e.hom) ∧ Represents K (inr A B ≫ e.hom) := by
  have := A.compactSpace
  have := B.compactSpace
  have hi' : IsOpen (range i) := by
    rw [← hc.symm.compl_eq]
    exact (isCompact_range hj.isEmbedding.continuous).isClosed.isOpen_compl
  have hj' : IsOpen (range j) := by
    rw [← hc.compl_eq]
    exact (isCompact_range hi.isEmbedding.continuous).isClosed.isOpen_compl
  have hi₁ : IsLocalDiffeomorph A.X.I C.X.I ∞ i := hi.isLocalDiffeomorph_of_isOpen_range hi'
  have hj₁ : IsLocalDiffeomorph B.X.I C.X.I ∞ j := hj.isLocalDiffeomorph_of_isOpen_range hj'
  let f : A ⟶ C := Quotient.mk _ (HaloMap.ofHom ⟨i, hi.contMDiff⟩ hi₁ H hH)
  let g : B ⟶ C := Quotient.mk _ (HaloMap.ofHom ⟨j, hj.contMDiff⟩ hj₁ K hK)
  obtain ⟨m, hf, hg⟩ := exists_desc f g
  have hmi z : base m ((openObj A).inl (openObj B) z) = i z :=
    congrFun ((base_comp _ _).symm.trans (congrArg base hf)) z
  have hmj z : base m ((openObj A).inr (openObj B) z) = j z :=
    congrFun ((base_comp _ _).symm.trans (congrArg base hg)) z
  have hm : IsLocalDiffeomorph (sum A B).X.I C.X.I ∞ (base m) := fun p => by
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := OpenManifold.exists_eq (Z := openObj A) (Z' := openObj B) p
    · exact ((openObj A).isLocalDiffeomorph_inl (openObj B) z).of_comp_right
        ((funext hmi : base m ∘ (openObj A).inl (openObj B) = i) ▸ hi₁ z)
    · exact ((openObj A).isLocalDiffeomorph_inr (openObj B) z).of_comp_right
        ((funext hmj : base m ∘ (openObj A).inr (openObj B) = j) ▸ hj₁ z)
  have hb : Function.Bijective (base m) := by
    refine ⟨fun p q hpq => ?_, fun c => ?_⟩
    · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := OpenManifold.exists_eq (Z := openObj A) (Z' := openObj B) p <;>
        obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := OpenManifold.exists_eq (Z := openObj A) (Z' := openObj B) q
      · exact congrArg _ (hi.isEmbedding.injective ((hmi z).symm.trans (hpq.trans (hmi w))))
      · exact (hc.disjoint.ne_of_mem ⟨z, rfl⟩ ⟨w, rfl⟩
          ((hmi z).symm.trans (hpq.trans (hmj w)))).elim
      · exact (hc.disjoint.ne_of_mem ⟨w, rfl⟩ ⟨z, rfl⟩
          ((hmi w).symm.trans (hpq.symm.trans (hmj z)))).elim
      · exact congrArg _ (hj.isEmbedding.injective ((hmj z).symm.trans (hpq.trans (hmj w))))
    · obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := hc.codisjoint.eq_top.ge (mem_univ c)
      exacts [⟨_, hmi z⟩, ⟨_, hmj z⟩]
  have := isIso_of_base (hm.diffeomorphOfBijective hb) rfl
  exact ⟨asIso m, hf ▸ ⟨_, rfl, rfl, fun _ => .of_forall fun _ => rfl,
    fun _ => .of_forall fun _ => rfl⟩, hg ▸ ⟨_, rfl, rfl, fun _ => .of_forall fun _ => rfl,
    fun _ => .of_forall fun _ => rfl⟩⟩

section

variable {A' B' C' : HaloCat n} {i : A.X.M → C.X.M} {j : B.X.M → C.X.M} {i' : A'.X.M → C'.X.M}
  {j' : B'.X.M → C'.X.M} {H : A.halo.Hom C.halo i} {K : B.halo.Hom C.halo j}
  {H' : A'.halo.Hom C'.halo i'} {K' : B'.halo.Hom C'.halo j'}
  (h : IsSmoothEmbedding A.X.I C.X.I ∞ i ∧ IsSmoothEmbedding B.X.I C.X.I ∞ j ∧
    IsCompl (range i) (range j) ∧ H.PreservesCoorientation ∧ K.PreservesCoorientation)
  (h' : IsSmoothEmbedding A'.X.I C'.X.I ∞ i' ∧ IsSmoothEmbedding B'.X.I C'.X.I ∞ j' ∧
    IsCompl (range i') (range j') ∧ H'.PreservesCoorientation ∧ K'.PreservesCoorientation)

include h h'

/-- Two isomorphisms of haloed manifolds combine in exactly one way to one of disjoint unions. -/
theorem exists_iso_iff (f : A ≅ A') (g : B ≅ B') : ∃ m : C ≅ C',
    ∀ {p : HaloedObject.HaloDiffeo A A'} {q : HaloedObject.HaloDiffeo B B'}
      {r : HaloedObject.HaloDiffeo C C'}, homOf p = f.hom → homOf q = g.hom →
      (homOf r = m.hom ↔ H.Commutes r.hom p.hom H' ∧ K.Commutes r.hom q.hom K') := by
  obtain ⟨e, h₁, h₂⟩ := exists_iso_sum h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  obtain ⟨e', h₁', h₂'⟩ := exists_iso_sum h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2
  obtain ⟨m, hm₁, hm₂⟩ := exists_desc (f.hom ≫ inl A' B') (g.hom ≫ inr A' B')
  obtain ⟨m', hm₁', hm₂'⟩ := exists_desc (f.inv ≫ inl A B) (g.inv ≫ inr A B)
  let i : sum A B ≅ sum A' B' := ⟨m, m',
    hom_ext (by rw [reassoc_of% hm₁, hm₁', f.hom_inv_id_assoc, Category.comp_id])
      (by rw [reassoc_of% hm₂, hm₂', g.hom_inv_id_assoc, Category.comp_id]),
    hom_ext (by rw [reassoc_of% hm₁', hm₁, f.inv_hom_id_assoc, Category.comp_id])
      (by rw [reassoc_of% hm₂', hm₂, g.inv_hom_id_assoc, Category.comp_id])⟩
  have hi₁ : (inl A B ≫ e.hom) ≫ e.inv ≫ m ≫ e'.hom = f.hom ≫ inl A' B' ≫ e'.hom := by
    rw [Category.assoc, e.hom_inv_id_assoc, reassoc_of% hm₁]
  have hi₂ : (inr A B ≫ e.hom) ≫ e.inv ≫ m ≫ e'.hom = g.hom ≫ inr A' B' ≫ e'.hom := by
    rw [Category.assoc, e.hom_inv_id_assoc, reassoc_of% hm₂]
  refine ⟨e.symm ≪≫ i ≪≫ e', fun {p q r} hp hq => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · have hr := hr ▸ represents_homOf r
    exact ⟨h₁.commutes hr (hp ▸ represents_homOf p) h₁' hi₁,
      h₂.commutes hr (hq ▸ represents_homOf q) h₂' hi₂⟩
  · have e₁ := h₁.eq_of_commutes (represents_homOf r) (hp ▸ represents_homOf p) h₁' hr.1
    have e₂ := h₂.eq_of_commutes (represents_homOf r) (hq ▸ represents_homOf q) h₂' hr.2
    refine (cancel_epi e.hom).1 (hom_ext ?_ ?_)
    · exact (Category.assoc _ _ _).symm.trans (e₁.trans (hi₁.symm.trans (Category.assoc _ _ _)))
    · exact (Category.assoc _ _ _).symm.trans (e₂.trans (hi₂.symm.trans (Category.assoc _ _ _)))

/-- An isomorphism of disjoint unions is determined by its germs along the summands. -/
theorem eq_of_commutes {p p' : HaloedObject.HaloDiffeo A A'} {q q' : HaloedObject.HaloDiffeo B B'}
    {r r' : HaloedObject.HaloDiffeo C C'}
    (hp : (Quot.mk _ p : HaloedObject.HaloIso A A') = Quot.mk _ p')
    (hq : (Quot.mk _ q : HaloedObject.HaloIso B B') = Quot.mk _ q')
    (e : H.Commutes r.hom p.hom H' ∧ K.Commutes r.hom q.hom K')
    (e' : H.Commutes r'.hom p'.hom H' ∧ K.Commutes r'.hom q'.hom K') :
    (Quot.mk _ r : HaloedObject.HaloIso C C') = Quot.mk _ r' := by
  obtain ⟨m, hm⟩ := exists_iso_iff h h' (asIso (homOf p)) (asIso (homOf q))
  exact homOf_eq_iff.1 (((hm rfl rfl).2 e).trans
    ((hm (homOf_eq_iff.2 hp).symm (homOf_eq_iff.2 hq).symm).2 e').symm)

end

end HaloCat

end AdditionalLemmas
