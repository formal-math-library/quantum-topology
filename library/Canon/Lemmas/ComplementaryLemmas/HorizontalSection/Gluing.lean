import Canon.AlgebraicGeometry.RanSpace.HorizontalDisk.Section

/-!
# Horizontal sections over formal completions: restriction and gluing

A horizontal section of an affine scheme with a connection over the formal completion along a closed
subset restricts to smaller closed subsets and pulls back along changes of the parameters.  Over the
union of two disjoint closed subsets it is a pair of horizontal sections.

## Main results

* `ComplementaryLemmas.HorizontalSection.map_id`, `ComplementaryLemmas.HorizontalSection.map_comp`: pullback is
  functorial.
* `ComplementaryLemmas.HorizontalSection.bijective_restrict`: gluing over a disjoint union.
-/

universe u

open TensorProduct

namespace ComplementaryLemmas.HorizontalSection

variable {k R A : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra R A]
  {nabla : Derivation k R R → A → A} {B B' B'' : Type u} [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [CommRing B''] [Algebra k B''] {I I₁ I₂ : Ideal (R ⊗[k] B)}
  {I' : Ideal (R ⊗[k] B')} {I'' : Ideal (R ⊗[k] B'')}

/-- A value over a closed subscheme gives the values over the smaller ones. -/
theorem toFun_eq_mk (s : HorizontalSection nabla B I) {J J' : Ideal (R ⊗[k] B)}
    (hJ : I ≤ J.radical) (hJ' : I ≤ J'.radical) (h : J ≤ J') {a : A} {g : R ⊗[k] B}
    (hg : s.toFun J hJ a = Ideal.Quotient.mk J g) : s.toFun J' hJ' a = Ideal.Quotient.mk J' g := by
  rw [← s.compatible hJ hJ' h, hg]
  rfl

/-- The values of a pullback are the pullbacks of the values. -/
theorem map_toFun_eq_mk (s : HorizontalSection nabla B I) (φ : B →ₐ[k] B')
    (h : I ≤ I'.comap (baseChange (R := R) φ)) {K : Ideal (R ⊗[k] B)} (hK : I ≤ K.radical)
    {J : Ideal (R ⊗[k] B')} (hJ : I' ≤ J.radical) (hKJ : K ≤ J.comap (baseChange φ)) {a : A}
    {g : R ⊗[k] B} (hg : s.toFun K hK a = Ideal.Quotient.mk K g) :
    (s.map φ h).toFun J hJ a = Ideal.Quotient.mk J (baseChange φ g) := by
  refine (congrArg (Ideal.quotientMapₐ J (baseChange φ) le_rfl)
    (s.toFun_eq_mk hK (h.trans ((Ideal.comap_mono hJ).trans (Ideal.comap_radical _ _).le)) hKJ
      hg)).trans ?_
  exact Ideal.quotientMap_mk (H := le_rfl)

/-- The restriction to a smaller closed subset has the same values. -/
theorem restrict_toFun (s : HorizontalSection nabla B I)
    (h : I ≤ I₁.comap (baseChange (R := R) (AlgHom.id k B))) {J : Ideal (R ⊗[k] B)}
    (hJ : I₁ ≤ J.radical) (hJ' : I ≤ J.radical) :
    (s.map (AlgHom.id k B) h).toFun J hJ = s.toFun J hJ' := by
  refine AlgHom.ext fun a => ?_
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (s.toFun J hJ' a)
  have hb : (baseChange (AlgHom.id k B) : R ⊗[k] B →ₐ[R] R ⊗[k] B) = AlgHom.id R _ :=
    Algebra.TensorProduct.map_id
  rw [← hg, s.map_toFun_eq_mk _ h hJ' hJ (by rw [hb]; exact le_rfl) hg.symm, hb]
  rfl

/-- The pullback along the identity changes nothing. -/
theorem map_id (s : HorizontalSection nabla B I)
    (h : I ≤ I.comap (baseChange (R := R) (AlgHom.id k B))) : s.map (AlgHom.id k B) h = s :=
  HorizontalSection.ext (funext₂ fun _ hJ => s.restrict_toFun h hJ hJ)

/-- A pullback of a pullback is the pullback along the composite. -/
theorem map_comp (s : HorizontalSection nabla B I) (φ : B →ₐ[k] B') (ψ : B' →ₐ[k] B'')
    (h : I ≤ I'.comap (baseChange (R := R) φ)) (h' : I' ≤ I''.comap (baseChange (R := R) ψ))
    (h'' : I ≤ I''.comap (baseChange (R := R) (ψ.comp φ))) :
    (s.map φ h).map ψ h' = s.map (ψ.comp φ) h'' := by
  refine HorizontalSection.ext (funext₂ fun J hJ => AlgHom.ext fun a => ?_)
  have hb (x : R ⊗[k] B) : baseChange (R := R) (ψ.comp φ) x = baseChange ψ (baseChange φ x) := by
    induction x with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
    | tmul r b => simp
  have hK : I ≤ (J.comap (baseChange (R := R) (ψ.comp φ))).radical :=
    h''.trans ((Ideal.comap_mono hJ).trans (Ideal.comap_radical _ _).le)
  have hK' : I' ≤ (J.comap (baseChange (R := R) ψ)).radical :=
    h'.trans ((Ideal.comap_mono hJ).trans (Ideal.comap_radical _ _).le)
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (s.toFun _ hK a)
  rw [s.map_toFun_eq_mk _ h'' hK hJ le_rfl hg.symm, hb]
  exact map_toFun_eq_mk _ ψ h' hK' hJ le_rfl (s.map_toFun_eq_mk φ h hK hK' (fun x hx =>
    (congrArg (· ∈ J) (hb x)).mp hx) hg.symm)

/-- A closed subscheme supported in the union of two disjoint closed subsets is the disjoint union
of its parts in each of them. -/
theorem exists_parts {S : Type*} [CommRing S] {I₁ I₂ J : Ideal S} (h : I₁ ⊔ I₂ = ⊤)
    (hJ : I₁ ⊓ I₂ ≤ J.radical) : ∃ J₁ J₂ : Ideal S, I₁ ≤ J₁.radical ∧ I₂ ≤ J₂.radical ∧
      J₁ ⊓ J₂ = J ∧ IsCoprime J₁ J₂ ∧ (∀ J', J ≤ J' → I₁ ≤ J'.radical → J₁ ≤ J') ∧
        ∀ J', J ≤ J' → I₂ ≤ J'.radical → J₂ ≤ J' := by
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : (1 : S) ∈ I₁ ⊔ I₂)
  have hc : IsCoprime u v := ⟨1, 1, by rw [one_mul, one_mul, huv]⟩
  obtain ⟨n, hn⟩ := hJ ⟨I₁.mul_mem_right v hu, I₂.mul_mem_left u hv⟩
  rw [mul_pow] at hn
  have key {I₁ I₂ : Ideal S} {u v : S} (hJ : I₁ ⊓ I₂ ≤ J.radical) (hu : u ∈ I₁) (hv : v ∈ I₂)
      (huv : u + v = 1) (hn : u ^ n * v ^ n ∈ J) : I₁ ≤ (J ⊔ Ideal.span {u ^ n}).radical ∧
        ∀ J', J ≤ J' → I₁ ≤ J'.radical → J ⊔ Ideal.span {u ^ n} ≤ J' := by
    refine ⟨fun x hx => ?_, fun J' hJJ' hJ' =>
      sup_le hJJ' ((Ideal.span_singleton_le_iff_mem _).2 ?_)⟩
    · have h₁ : u ∈ (J ⊔ Ideal.span {u ^ n}).radical :=
        ⟨n, Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)⟩
      have h₂ : x * v ∈ (J ⊔ Ideal.span {u ^ n}).radical :=
        Ideal.radical_mono le_sup_left (hJ ⟨I₁.mul_mem_right v hx, I₂.mul_mem_left x hv⟩)
      have h₃ := Ideal.add_mem _ (Ideal.mul_mem_left _ x h₁) h₂
      rwa [← mul_add, huv, mul_one] at h₃
    · obtain ⟨m, hm⟩ := hJ' hu
      have hc : IsCoprime u v := ⟨1, 1, by rw [one_mul, one_mul, huv]⟩
      obtain ⟨a, b, hab⟩ := hc.pow (m := m) (n := n)
      have h₃ := Ideal.add_mem _ (Ideal.mul_mem_left J' (a * u ^ n) hm)
        (Ideal.mul_mem_left J' b (hJJ' hn))
      rwa [show a * u ^ n * u ^ m + b * (u ^ n * v ^ n) = u ^ n * (a * u ^ m + b * v ^ n) by ring,
        hab, mul_one] at h₃
  obtain ⟨h₁, h₁'⟩ := key hJ hu hv huv hn
  obtain ⟨h₂, h₂'⟩ := key (I₁ := I₂) (I₂ := I₁) (by rwa [inf_comm]) hv hu (by rwa [add_comm])
    (by rwa [mul_comm])
  have hco : IsCoprime (J ⊔ Ideal.span {u ^ n}) (J ⊔ Ideal.span {v ^ n}) := by
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff, ← (Ideal.isCoprime_iff_sup_eq.1
      ((Ideal.isCoprime_span_singleton_iff _ _).2 (hc.pow (m := n) (n := n))))]
    exact sup_le_sup le_sup_right le_sup_right
  refine ⟨_, _, h₁, h₂, le_antisymm ?_ (le_inf le_sup_left le_sup_left), hco, h₁', h₂'⟩
  rw [← Ideal.mul_eq_inf_of_isCoprime hco, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup,
    Ideal.span_singleton_mul_span_singleton]
  exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left)
    (sup_le Ideal.mul_le_right ((Ideal.span_singleton_le_iff_mem _).2 hn))

/-- Functions on a closed subscheme of a disjoint union are equal if they are so on all closed
subschemes of the two parts. -/
theorem eq_of_parts {S : Type*} [CommRing S] {I₁ I₂ J : Ideal S} (h : I₁ ⊔ I₂ = ⊤)
    (hJ : I₁ ⊓ I₂ ≤ J.radical) {x y : S ⧸ J}
    (h₁ : ∀ J' (h : J ≤ J'), I₁ ≤ J'.radical →
      Ideal.Quotient.factor h x = Ideal.Quotient.factor h y)
    (h₂ : ∀ J' (h : J ≤ J'), I₂ ≤ J'.radical →
      Ideal.Quotient.factor h x = Ideal.Quotient.factor h y) : x = y := by
  obtain ⟨J₁, J₂, hJ₁, hJ₂, rfl, -, -, -⟩ := exists_parts h hJ
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact Ideal.Quotient.eq.2 ⟨Ideal.Quotient.eq.1 (h₁ J₁ inf_le_left hJ₁),
    Ideal.Quotient.eq.1 (h₂ J₂ inf_le_right hJ₂)⟩

/-- Compatible maps to the closed subschemes of two disjoint parts come from one map to a closed
subscheme of the union. -/
theorem exists_glued {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S]
    [Algebra R S] {I₁ I₂ J : Ideal S} (h : I₁ ⊔ I₂ = ⊤) (hJ : I₁ ⊓ I₂ ≤ J.radical)
    {s₁ : ∀ J : Ideal S, I₁ ≤ J.radical → A →ₐ[R] S ⧸ J}
    {s₂ : ∀ J : Ideal S, I₂ ≤ J.radical → A →ₐ[R] S ⧸ J}
    (hs₁ : ∀ {J J' : Ideal S} (hJ : I₁ ≤ J.radical) (hJ' : I₁ ≤ J'.radical) (h : J ≤ J') (a : A),
      Ideal.Quotient.factor h (s₁ J hJ a) = s₁ J' hJ' a)
    (hs₂ : ∀ {J J' : Ideal S} (hJ : I₂ ≤ J.radical) (hJ' : I₂ ≤ J'.radical) (h : J ≤ J') (a : A),
      Ideal.Quotient.factor h (s₂ J hJ a) = s₂ J' hJ' a) :
    ∃ f : A →ₐ[R] S ⧸ J,
      (∀ J' (h : J ≤ J') (h' : I₁ ≤ J'.radical) a,
        Ideal.Quotient.factor h (f a) = s₁ J' h' a) ∧
      ∀ J' (h : J ≤ J') (h' : I₂ ≤ J'.radical) a,
        Ideal.Quotient.factor h (f a) = s₂ J' h' a := by
  obtain ⟨J₁, J₂, hJ₁, hJ₂, rfl, hc, h₁, h₂⟩ := exists_parts h hJ
  let e := Ideal.quotientInfEquivQuotientProd J₁ J₂ hc
  have he (x) : e x = (Ideal.Quotient.factor inf_le_left x, Ideal.Quotient.factor inf_le_right x) :=
    Prod.ext (Ideal.quotientInfEquivQuotientProd_fst J₁ J₂ hc x)
      (Ideal.quotientInfEquivQuotientProd_snd J₁ J₂ hc x)
  let f : A →ₐ[R] S ⧸ J₁ ⊓ J₂ :=
    { e.symm.toRingHom.comp ((s₁ J₁ hJ₁).toRingHom.prod (s₂ J₂ hJ₂).toRingHom) with
      commutes' := fun r => (e.symm_apply_eq).2 (by
        rw [he]
        exact Prod.ext ((s₁ J₁ hJ₁).commutes r) ((s₂ J₂ hJ₂).commutes r)) }
  have hf (a : A) : e (f a) = (s₁ J₁ hJ₁ a, s₂ J₂ hJ₂ a) := e.apply_symm_apply _
  refine ⟨f, fun J' h h' a => ?_, fun J' h h' a => ?_⟩
  · have e₁ : Ideal.Quotient.factor inf_le_left (f a) = s₁ J₁ hJ₁ a :=
      (congrArg Prod.fst (he (f a))).symm.trans (congrArg Prod.fst (hf a))
    rw [← hs₁ hJ₁ h' (h₁ J' h h'), ← e₁]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f a)
    rw [← hb]
    rfl
  · have e₁ : Ideal.Quotient.factor inf_le_right (f a) = s₂ J₂ hJ₂ a :=
      (congrArg Prod.snd (he (f a))).symm.trans (congrArg Prod.snd (hf a))
    rw [← hs₂ hJ₂ h' (h₂ J' h h'), ← e₁]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f a)
    rw [← hb]
    rfl

/-- **Gluing over a disjoint union.**  A horizontal section along the union of two disjoint closed
subsets is a pair of horizontal sections. -/
theorem bijective_restrict (h : I₁ ⊔ I₂ = ⊤) :
    Function.Bijective fun s : HorizontalSection nabla B (I₁ ⊓ I₂) =>
      (s.map (I' := I₁) (AlgHom.id k B) (by simp),
        s.map (I' := I₂) (AlgHom.id k B) (by simp)) := by
  refine ⟨fun s t hst => HorizontalSection.ext (funext₂ fun J hJ => AlgHom.ext fun a =>
    eq_of_parts h hJ (fun J' hJJ' hJ' => ?_) fun J' hJJ' hJ' => ?_), fun s => ?_⟩
  · have hJ₂ : I₁ ⊓ I₂ ≤ J'.radical := inf_le_left.trans hJ'
    rw [s.compatible hJ hJ₂, t.compatible hJ hJ₂, ← s.restrict_toFun (by simp) hJ' hJ₂,
      ← t.restrict_toFun (by simp) hJ' hJ₂]
    exact congrArg (fun u => u.1.toFun J' hJ' a) hst
  · have hJ₂ : I₁ ⊓ I₂ ≤ J'.radical := inf_le_right.trans hJ'
    rw [s.compatible hJ hJ₂, t.compatible hJ hJ₂, ← s.restrict_toFun (by simp) hJ' hJ₂,
      ← t.restrict_toFun (by simp) hJ' hJ₂]
    exact congrArg (fun u => u.2.toFun J' hJ' a) hst
  choose f hf₁ hf₂ using fun (J : Ideal (R ⊗[k] B)) (hJ : I₁ ⊓ I₂ ≤ J.radical) =>
    exists_glued h hJ s.1.compatible s.2.compatible
  let t : HorizontalSection nabla B (I₁ ⊓ I₂) :=
    { toFun := f
      compatible := fun hJ hJ' hJJ' a => eq_of_parts h hJ' (fun K hK hK' => by
          rw [hf₁ _ hJ' K hK hK', ← hf₁ _ hJ K (hJJ'.trans hK) hK']
          exact Ideal.Quotient.factor_comp_apply hJJ' hK _) fun K hK hK' => by
          rw [hf₂ _ hJ' K hK hK', ← hf₂ _ hJ K (hJJ'.trans hK) hK']
          exact Ideal.Quotient.factor_comp_apply hJJ' hK _
      horizontal := fun θ J hJ hJ' a x hx => eq_of_parts h hJ (fun K hK hK' => by
          have hK₂ := hK'.trans (Ideal.radical_pow _ two_ne_zero).ge
          rw [hf₁ _ hJ K hK hK', s.1.horizontal θ hK' hK₂ a x (by
            rw [← hf₁ _ hJ' _ (Ideal.pow_right_mono hK 2) hK₂, hx]
            rfl)]
          rfl) fun K hK hK' => by
          have hK₂ := hK'.trans (Ideal.radical_pow _ two_ne_zero).ge
          rw [hf₂ _ hJ K hK hK', s.2.horizontal θ hK' hK₂ a x (by
            rw [← hf₂ _ hJ' _ (Ideal.pow_right_mono hK 2) hK₂, hx]
            rfl)]
          rfl }
  have hfac {J : Ideal (R ⊗[k] B)} (x : (R ⊗[k] B) ⧸ J) : Ideal.Quotient.factor le_rfl x = x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  refine ⟨t, Prod.ext (HorizontalSection.ext (funext₂ fun J hJ => AlgHom.ext fun a => ?_))
    (HorizontalSection.ext (funext₂ fun J hJ => AlgHom.ext fun a => ?_))⟩
  · exact (AlgHom.congr_fun (t.restrict_toFun (by simp) hJ (inf_le_left.trans hJ)) a).trans
      ((hfac _).symm.trans (hf₁ _ _ J le_rfl hJ a))
  · exact (AlgHom.congr_fun (t.restrict_toFun (by simp) hJ (inf_le_right.trans hJ)) a).trans
      ((hfac _).symm.trans (hf₂ _ _ J le_rfl hJ a))

end ComplementaryLemmas.HorizontalSection
