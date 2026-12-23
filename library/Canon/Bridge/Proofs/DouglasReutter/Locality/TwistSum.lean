/-
A twisted change of order keeps the sums.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.TwistLabels

/-!
# The sum after a twisted change of order

With the labels changed by a twist and the twisted frames at the moved tetrahedra, the weights
of the simplices below dimension four stay, and so do those of the unmoved 4-simplices.  When
those of the moved 4-simplices stay as well, so does the sum over a closed signed complex.

* `DouglasReutter.Locality.Twist.Pattern.TetTwist.IsAdapted`: the twisted frames.
* `DouglasReutter.Locality.Twist.Pattern.TetTwist.complexSum_eq`: the sum stays.
-/

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal
open scoped Classical

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  {h : M.IsPrefusion k} {P : M.PlanarPivotal} {S : Pivotal P} {T : Twist h S}
  {ω : Palette M} 
  {V : Type*} [LinearOrder V] {K : T.Pattern V} {R : Choice ω V}

/-- The weight of a fitting triangle with the edges labelled by the objects `o`. -/
theorem weight_triangle (σ : Finset V → ℤˣ) {f : Finset V → Label ω k} {o : Finset V → B}
    {t : Finset V} (h3 : t.card = 3) (ho : ∀ e ⊆ t, e.card = 2 → IsObj (f e) (o e))
    {A X Y : B} {g : ω.hom A X Y} (hft : f t = .ofTri g) (hg : FitsTri R t g.1) :
    weight h S R σ f t = if HasEdges o t (f t) then h.dim S g.1 else 0 := by
  obtain ⟨x, y, z, hxy, hyz, rfl⟩ := exists_lt_lt_eq h3
  obtain ⟨e₀, e₁, e₂⟩ := orderEmbOfFin_three hxy hyz rfl h3
  obtain ⟨-, -, -, hgR⟩ := hg.mem hxy hyz
  rw [weight, if_neg (by omega), if_neg (by omega), dif_pos h3]
  simp only [e₀, e₁, e₂, hft, triWeight]
  have hobj : ∀ e ⊆ ({x, y, z} : Finset V), e.card = 2 → ∀ W : B, IsObj (f e) W ↔ o e = W := by
    intro e he h2 W
    have := ho e he h2
    rcases hfe : f e with a | l <;> rw [hfe] at this
    · have : a.1 = o e := this
      change a.1 = W ↔ o e = W
      rw [this]
    · exact this.elim
  rw [hobj {x, y} (by simp [Finset.insert_subset_iff]) (Finset.card_pair hxy.ne),
    hobj {y, z} (by simp) (Finset.card_pair hyz.ne),
    hobj {x, z} (by simp [Finset.insert_subset_iff]) (Finset.card_pair (hxy.trans hyz).ne)]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨hA, hX, hY, -⟩
    subst hA hX hY
    exact ⟨x, y, z, hxy, hyz, rfl, g, rfl⟩
  · rintro ⟨x', y', z', hxy', hyz', e, g', hg'⟩
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_triple_eq hxy hyz hxy' hyz' e
    have := congrArg rawTri (Sum.inl.inj (Sum.inr.inj hg'))
    exact ⟨(congrArg (·.1) this).symm, (congrArg (·.2.1) this).symm,
      (congrArg (·.2.2.1) this).symm, hgR⟩

namespace Twist.Pattern.TetTwist

variable (Θ : K.TetTwist R)

/-- The label of a moved tetrahedron. -/
theorem label_of_moved {s : Finset V} (hm : K.moved s) (τ : TetLabel ω)
    (i : Fin (Module.finrank k (τ.left ⟶ τ.right))) :
    Θ.label s (.ofTet τ i) = .ofTet (Θ.tet τ) (Fin.cast (Θ.finrank_tet τ) i) := by
  have key : ∀ x, Θ.state s τ = x → ∀ hx,
      (Label.ofTet (Θ.state s τ) (Fin.cast (Θ.finrank_state s τ) i) : Label _ k) =
        .ofTet x (Fin.cast hx i) := by
    rintro x rfl hx
    rfl
  exact key _ (if_pos hm) _

/-- The label of an unmoved tetrahedron. -/
theorem label_of_not_moved {s : Finset V} (hm : ¬K.moved s) (τ : TetLabel ω)
    (i : Fin (Module.finrank k (τ.left ⟶ τ.right))) :
    Θ.label s (.ofTet τ i) = .ofTet (τ.map (T.le_palette ω)) i := by
  have key : ∀ x, Θ.state s τ = x → ∀ hx,
      (Label.ofTet (Θ.state s τ) (Fin.cast (Θ.finrank_state s τ) i) : Label _ k) =
        .ofTet x (Fin.cast hx i) := by
    rintro x rfl hx
    rfl
  exact key _ (if_neg hm) rfl

/-- The frames that the twist carries to the moved tetrahedra, the standard ones elsewhere. -/
structure IsAdapted (Φ : Finset V → Frame h S (T.palette ω)) : Prop where
  /-- The basis is the image of the dual family. -/
  basis {s : Finset V} {τ : TetLabel ω} : K.moved s → FitsTet R s τ → ∀ i,
    (Φ (s.image K.perm)).basis (Θ.tet τ) (Fin.cast (Θ.finrank_tet τ) i) =
      Θ.pos τ (τ.dualFamily h S i)
  /-- The dual family is the image of the basis. -/
  dual {s : Finset V} {τ : TetLabel ω} : K.moved s → FitsTet R s τ → ∀ i,
    (Φ (s.image K.perm)).dual (Θ.tet τ) (Fin.cast (Θ.finrank_tet τ) i) =
      Θ.neg τ (τ.posBasis h i)
  std {s : Finset V} : ¬K.moved s → Φ (s.image K.perm) = stdFrame _ h S

/-- **The twisted frames exist.** -/
theorem exists_frame (hR : R.IsComplete) :
    ∃ Φ : Finset V → Frame h S (T.palette ω), Θ.IsAdapted Φ := by
  have key : ∀ (s : Finset V) (τ' : TetLabel (T.palette ω)),
      ∃ (b : Module.Basis (Fin (Module.finrank k (τ'.left ⟶ τ'.right))) k (τ'.left ⟶ τ'.right))
        (d : Fin (Module.finrank k (τ'.left ⟶ τ'.right)) → (τ'.right ⟶ τ'.left)),
        (∀ i a, h.tracePairing S τ'.right τ'.left (d i) a = b.repr a i) ∧
          ∀ τ, K.moved s → FitsTet R s τ → ∀ e : Θ.tet τ = τ', ∀ i,
            b (Fin.cast (e ▸ Θ.finrank_tet τ) i) = e ▸ Θ.pos τ (τ.dualFamily h S i) ∧
            d (Fin.cast (e ▸ Θ.finrank_tet τ) i) = e ▸ Θ.neg τ (τ.posBasis h i) := by
    intro s τ'
    by_cases hex : ∃ τ, K.moved s ∧ FitsTet R s τ ∧ Θ.tet τ = τ'
    swap
    · exact ⟨(stdFrame _ h S).basis τ', (stdFrame _ h S).dual τ', (stdFrame _ h S).pairing τ',
        fun τ hm hτ e => absurd ⟨τ, hm, hτ, e⟩ hex⟩
    obtain ⟨τ, hm, hτ, rfl⟩ := hex
    refine ⟨((τ.dualBasis h S).map (Θ.pos τ)).reindex (finCongr (Θ.finrank_tet τ)),
      fun i => Θ.neg τ (τ.posBasis h (Fin.cast (Θ.finrank_tet τ).symm i)), fun i a => ?_, ?_⟩
    · set b := ((τ.dualBasis h S).map (Θ.pos τ)).reindex (finCongr (Θ.finrank_tet τ)) with hb
      suffices h.tracePairing S (Θ.tet τ).right (Θ.tet τ).left
          (Θ.neg τ (τ.posBasis h (Fin.cast (Θ.finrank_tet τ).symm i))) = b.coord i from
        (LinearMap.congr_fun this a).trans (b.coord_apply i a)
      refine b.ext fun m => ?_
      obtain ⟨m, rfl⟩ := (finCongr (Θ.finrank_tet τ)).surjective m
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, hb, Module.Basis.reindex_apply,
        Equiv.symm_apply_apply, Module.Basis.map_apply, Θ.pairing, τ.dualBasis_apply]
      refine ((stdFrame ω h S).pairing τ m (τ.posBasis h _)).trans ?_
      change (τ.posBasis h).repr (τ.posBasis h _) m = _
      rw [Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      exact if_congr ⟨fun e => e ▸ by simp, fun e => by simp [← e]⟩ rfl rfl
    · intro τ₁ hm hτ₁ e i
      have hst : Θ.state s τ₁ = Θ.state s τ := by simp [state, if_pos hm, e]
      obtain rfl := Θ.eq_of_state_eq hR hτ₁ hτ hst
      simp [TetLabel.dualBasis_apply]
  choose b d hpair hadapt using key
  refine ⟨fun t => if K.moved (t.image K.perm.symm) then
    ⟨b (t.image K.perm.symm), d (t.image K.perm.symm), hpair (t.image K.perm.symm)⟩
      else stdFrame _ h S, ?_, ?_, ?_⟩
  · intro s τ hm hτ i
    simp only [K.image_symm_image, if_pos hm]
    exact (hadapt s _ τ hm hτ rfl i).1
  · intro s τ hm hτ i
    simp only [K.image_symm_image, if_pos hm]
    exact (hadapt s _ τ hm hτ rfl i).2
  · intro s hm
    simp only [K.image_symm_image, if_neg hm]

/-- **The weights below dimension four stay.** -/
theorem weight_push (hR : R.IsComplete)
    (hS : S.IsSpherical)
    (σ τ' : Finset V → ℤˣ) {f : Finset V → Label ω k} {s : Finset V} (h4 : s.card ≤ 4)
    (hfit : ∀ t ⊆ s, 2 ≤ t.card → Fits R t (f t)) :
    weight h S (K.choice R) τ' (Θ.push f) (s.image K.perm) = weight h S R σ f s := by
  have hc : (s.image K.perm).card = s.card := Finset.card_image_of_injective _ K.perm.injective
  have hpush : ∀ t ⊆ s, Θ.push f (t.image K.perm) = Θ.label t (f t) := fun t _ => by
    rw [push, K.image_symm_image]
  obtain h1 | h2 | h3 | h4' | h0 :
      s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 ∨ s.card = 0 := by omega
  · rw [weight, if_pos (hc.trans h1), weight, if_pos h1]
  · rw [weight, if_neg (by omega), if_pos (hc.trans h2), weight, if_neg (by omega), if_pos h2,
      hpush s subset_rfl]
    have hl := hfit s subset_rfl h2.ge
    rcases hfs : f s with a | ⟨A, X, Y, g⟩ | ⟨τ, i⟩ <;> rw [hfs] at hl
    · rw [show Θ.label s (.inl a) = K.low s (.inl a) from rfl]
      simp only [low, edgeWeight]
      rw [if_pos hl.2, if_pos ⟨a.1, by rw [K.image_symm_image]; exact hl.2,
        by rw [K.image_symm_image]⟩]
      congr 1
      by_cases hm : K.moved s
      · simp only [edge, if_pos hm]
        exact Reorder.simpleDim_dualObj S h hS (ω.isSimple_of_mem a.2)
      · simp only [edge, if_neg hm]
    · obtain ⟨x, y, z, hxy, hyz, rfl, -⟩ := hl
      exact absurd h2 (by rw [Finset.card_eq_three.2
        ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩]; omega)
    · obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, -⟩ := hl
      exact absurd h2 (by rw [card_four hab hbc hcd]; omega)
  · have hl := hfit s subset_rfl (by omega)
    rcases hfs : f s with a | ⟨A, X, Y, g⟩ | ⟨τ, i⟩ <;> rw [hfs] at hl
    · exact absurd hl.1 (by omega)
    swap
    · obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, -⟩ := hl
      exact absurd h3 (by rw [card_four hab hbc hcd]; omega)
    let o : Finset V → B := fun e =>
      match f e with
      | .inl a => a.1
      | _ => A
    let o' : Finset V → B := fun e => K.edge (e.image K.perm.symm) (o (e.image K.perm.symm))
    have ho : ∀ e ⊆ s, e.card = 2 → IsObj (f e) (o e) ∧
        IsObj (Θ.push f (e.image K.perm)) (K.edge e (o e)) := by
      intro e he h2
      have hle := hfit e he h2.ge
      rw [hpush e he]
      rcases hfe : f e with a | ⟨A', X', Y', g'⟩ | ⟨τ, i⟩ <;> rw [hfe] at hle
      · simp only [o, hfe]
        exact ⟨rfl, rfl⟩
      · obtain ⟨x, y, z, hxy, hyz, rfl, -⟩ := hle
        exact absurd h2 (by rw [Finset.card_eq_three.2
          ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩]; omega)
      · obtain ⟨a, b, c, d, hab, hbc, hcd, rfl, -⟩ := hle
        exact absurd h2 (by rw [card_four hab hbc hcd]; omega)
    have ho' : ∀ e ⊆ s, e.card = 2 → o' (e.image K.perm) = K.edge e (o e) := fun e _ _ => by
      simp only [o', K.image_symm_image]
    rw [weight_triangle σ h3 (fun e he h2 => (ho e he h2).1) hfs hl]
    have hl' : FitsTri R s g.1 := hl
    obtain ⟨A', X', Y', g', hg', hdim⟩ : ∃ (A' X' Y' : B) (g' : (T.palette ω).hom A' X' Y'),
        K.low s (.ofTri g : Label ω k) = .ofTri g' ∧ h.dim S g'.1 = h.dim S g.1 := by
      by_cases hm : K.moved s
      · exact ⟨_, _, _, T.mapHom ω g, by rw [low, if_pos hm]; rfl,
          T.dim_map (ω.simple_of_mem g.2)⟩
      · exact ⟨_, _, _, ⟨g.1, (T.le_palette ω).hom _ _ _ g.2⟩,
          by rw [low, if_neg hm]; rfl, rfl⟩
    have hps : Θ.push f (s.image K.perm) = .ofTri g' := by rw [hpush s subset_rfl, hfs, ← hg']; rfl
    have hfit' := K.fitsTri_low (k := k) hl'
    rw [hg'] at hfit'
    rw [weight_triangle τ' (o := o') (hc.trans h3) (fun e he h2 => ?_) hps hfit', hdim]
    swap
    · obtain ⟨e, he', rfl⟩ := Finset.subset_image_iff.1 he
      rw [Finset.card_image_of_injective _ K.perm.injective] at h2
      rw [ho' e he' h2]
      exact (ho e he' h2).2
    refine if_congr ⟨fun hh => ?_, fun hh => ?_⟩ rfl rfl
    · rw [hps, ← hg'] at hh
      rw [hfs]
      refine (K.hasEdges_of_low hl' hh).congr fun e he h2 => ?_
      rw [ho' e he h2, K.edge_edge]
    · rw [hfs] at hh
      obtain ⟨x, y, z, hxy, hyz, rfl, g₀, hg₀⟩ := hh
      rw [hps, ← hg', show (Label.ofTri g : Label ω k) = .ofTri g₀ from hg₀]
      exact K.exists_listing hxy hyz ho' rfl rfl rfl
  · rw [weight_tetrahedron h S (K.choice R) τ' _ (hc.trans h4'),
      weight_tetrahedron h S R σ f h4', hpush s subset_rfl]
    have hl := hfit s subset_rfl (by omega)
    have h3 : ∀ t ⊆ s, t.card = 3 → Fits R t (f t) := fun t ht hc => hfit t ht (by omega)
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨τ₁, i₁, he, hτ₁⟩
      rcases hfs : f s with a | ⟨A, X, Y, g⟩ | ⟨τ, i⟩ <;> rw [hfs] at hl he
      · exact absurd hl.1 (by omega)
      · obtain ⟨x, y, z, hxy, hyz, rfl, -⟩ := hl
        exact absurd h4' (by rw [Finset.card_eq_three.2
          ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩]; omega)
      simp only [label, Sum.inr.injEq, Sigma.mk.injEq] at he
      obtain rfl := he.1
      exact ⟨τ, i, rfl, Θ.hasFaces_of_push hR hl h3 hτ₁⟩
    · rintro ⟨τ, i, he, hτ⟩
      exact ⟨_, _, by rw [he]; rfl, Θ.hasFaces_push hτ h3⟩
  · simp [weight, hc, h0]

/-- **The sum stays**, if the weights of the moved 4-simplices do. -/
theorem complexSum_eq (hR : R.IsComplete)
    (hS : S.IsSpherical)
    (hpent : ∀ Φ, Θ.IsAdapted Φ → ∀ (σ : Finset V → ℤˣ) (f : Finset V → Label ω k)
      {a b c d e : V}, a < b → b < c → c < d → d < e → K.moved {a, b, c, d, e} →
      ∀ (Q : PentLabel ω) c₀ c₁ c₂ c₃ c₄,
        f {b, c, d, e} = .ofTet Q.face₀ c₀ → f {a, c, d, e} = .ofTet Q.face₁ c₁ →
        f {a, b, d, e} = .ofTet Q.face₂ c₂ → f {a, b, c, e} = .ofTet Q.face₃ c₃ →
        f {a, b, c, d} = .ofTet Q.face₄ c₄ →
        FitsTet R {b, c, d, e} Q.face₀ → FitsTet R {a, c, d, e} Q.face₁ →
        FitsTet R {a, b, d, e} Q.face₂ → FitsTet R {a, b, c, e} Q.face₃ →
        FitsTet R {a, b, c, d} Q.face₄ →
          weightWith h S (K.choice R) Φ (relabelSign K.perm σ) (Θ.push f)
              (({a, b, c, d, e} : Finset V).image K.perm) =
            pentValue h S (decide (σ {a, b, c, d, e} = 1)) Q c₀ c₁ c₂ c₃ c₄)
    {F : Finset (Finset V)} (Sp : Finset V) {σ : Finset V → ℤˣ} (hF : IsClosedSigned F σ)
    (f₀ : Finset V → Label ω k) (f₁ : Finset V → Label (T.palette ω) k) :
    complexSum h S R σ (facesOf F Sp) f₀ =
      complexSum h S (K.choice R) (relabelSign K.perm σ)
        (facesOf (F.image (Finset.image K.perm)) (Sp.image K.perm)) f₁ := by
  obtain ⟨Φ, hΦ⟩ := Θ.exists_frame hR
  have hsub : ∀ s ∈ facesOf F Sp, ∀ t ⊆ s, 2 ≤ t.card → t.card ≤ 4 →
      t ∈ labelled (facesOf F Sp) := by
    intro s hs t hts h2 h4
    refine Finset.mem_filter.2 ⟨mem_facesOf.2 ?_, h2, h4⟩
    rcases mem_facesOf.1 hs with (rfl | ⟨f, hf, hsf⟩) | ⟨z, -, rfl⟩
    · simp [Finset.subset_empty.1 hts] at h2
    · exact .inl (.inr ⟨f, hf, hts.trans hsf⟩)
    · have := Finset.card_le_card hts
      simp at this
      omega
  refine complexSum_eq_complexSum_of_transport h S R (K.choice R) Φ K.perm hF.card_eq
    (hF.image K.perm) Θ.label ?_ ?_ ?_ ?_ f₀ f₁
  · intro s hs
    exact Θ.label_injOn hR (Finset.mem_filter.1 hs).2.1 (Finset.mem_filter.1 hs).2.2
  · intro s hs l' hl'
    exact Θ.exists_label_eq (Finset.mem_filter.1 hs).2.1 (Finset.mem_filter.1 hs).2.2 hl'
  · intro f hfit s hs h4
    exact Θ.weight_push hR hS σ _ h4 fun t hts h2 =>
      hfit t (hsub s hs t hts h2 ((Finset.card_le_card hts).trans h4))
  intro f hfit s hsF hw
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, rfl⟩ := exists_five_eq (hF.card_eq s hsF)
  obtain ⟨h5, her⟩ := erase_orderEmbOfFin_five hab hbc hcd hde
  set s : Finset V := {a, b, c, d, e}
  have hsD : s ∈ facesOf F Sp := mem_facesOf.2 (.inl (.inr ⟨s, hsF, subset_rfl⟩))
  have tet : ∀ i : Fin 5, ∃ τ j, f (s.erase (s.orderEmbOfFin h5 i)) = .ofTet τ j ∧
      HasFaces f (s.erase (s.orderEmbOfFin h5 i)) τ ∧
        FitsTet R (s.erase (s.orderEmbOfFin h5 i)) τ := by
    intro i
    have hm := Finset.orderEmbOfFin_mem s h5 i
    have hc : (s.erase (s.orderEmbOfFin h5 i)).card = 4 := by
      rw [Finset.card_erase_of_mem hm, h5]
    obtain ⟨τ, j, hj, hfaces⟩ :=
      exists_hasFaces_of_weight_ne_zero h S R σ hc (hw _ hm)
    refine ⟨τ, j, hj, hfaces, hfaces.fitsTet fun t ht h3 => hfit t ?_⟩
    exact hsub s hsD t (ht.trans (Finset.erase_subset _ _)) (by omega) (by omega)
  replace tet : ∀ i : Fin 5, ∃ τ j,
      f (![{b, c, d, e}, {a, c, d, e}, {a, b, d, e}, {a, b, c, e}, {a, b, c, d}] i) = .ofTet τ j ∧
      HasFaces f (![{b, c, d, e}, {a, c, d, e}, {a, b, d, e}, {a, b, c, e}, {a, b, c, d}] i) τ ∧
      FitsTet R (![{b, c, d, e}, {a, c, d, e}, {a, b, d, e}, {a, b, c, e}, {a, b, c, d}] i) τ :=
    fun i => her i ▸ tet i
  obtain ⟨τ₀, j₀, hj₀, hf₀, hR₀⟩ := tet 0
  obtain ⟨τ₁, j₁, hj₁, hf₁, hR₁⟩ := tet 1
  obtain ⟨τ₂, j₂, hj₂, hf₂, hR₂⟩ := tet 2
  obtain ⟨τ₃, j₃, hj₃, hf₃, hR₃⟩ := tet 3
  obtain ⟨τ₄, j₄, hj₄, hf₄, hR₄⟩ := tet 4
  simp only [Matrix.cons_val] at hj₀ hj₁ hj₂ hj₃ hj₄ hf₀ hf₁ hf₂ hf₃ hf₄ hR₀ hR₁ hR₂ hR₃ hR₄
  obtain ⟨Q, rfl, rfl, rfl, rfl, rfl⟩ := exists_pentLabel hab hbc hcd hde hf₀ hf₁ hf₂ hf₃ hf₄
  have hrhs : weight h S R σ f s = pentValue h S (decide (σ s = 1)) Q j₀ j₁ j₂ j₃ j₄ := by
    rw [← weightWith_std, weightWith_five h S R σ _ hab hbc hcd hde,
      ← pentWeight_eq h S (decide (σ s = 1)) Q j₀ j₁ j₂ j₃ j₄ rfl, ← pentWeightWith_std,
      hj₀, hj₁, hj₂, hj₃, hj₄]
    congr 1
    funext i
    fin_cases i <;> rfl
  change weightWith h S (K.choice R) Φ (relabelSign K.perm σ) (Θ.push f) _ = _
  rw [hrhs]
  by_cases hm : K.moved s
  · exact hpent Φ hΦ σ f hab hbc hcd hde hm Q _ _ _ _ _ hj₀ hj₁ hj₂ hj₃ hj₄ hR₀ hR₁ hR₂ hR₃ hR₄
  have hmono := K.strictMonoOn hm
  have hlab : ∀ t ⊆ s, ∀ τ i, f t = .ofTet τ i →
      Θ.push f (t.image K.perm) = .ofTet (τ.map (T.le_palette ω)) i ∧
        Φ (t.image K.perm) = stdFrame _ h S := fun t ht τ i ht' => by
    have hn := mt (K.moved_mono ht) hm
    exact ⟨by rw [push, K.image_symm_image, ht', Θ.label_of_not_moved hn], hΦ.std hn⟩
  obtain ⟨p₀, q₀⟩ := hlab _ (by simp [s]) _ _ hj₀
  obtain ⟨p₁, q₁⟩ := hlab _ (by simp [s, Finset.insert_subset_iff]) _ _ hj₁
  obtain ⟨p₂, q₂⟩ := hlab _ (by simp [s, Finset.insert_subset_iff]) _ _ hj₂
  obtain ⟨p₃, q₃⟩ := hlab _ (by simp [s, Finset.insert_subset_iff]) _ _ hj₃
  obtain ⟨p₄, q₄⟩ := hlab _ (by simp [s, Finset.insert_subset_iff]) _ _ hj₄
  have hσ : relabelSign K.perm σ (s.image K.perm) = σ s := by
    rw [relabelSign_image, permSign_of_strictMonoOn hmono, one_mul]
  simp only [s, Finset.image_insert, Finset.image_singleton] at p₀ p₁ p₂ p₃ p₄ q₀ q₁ q₂ q₃ q₄ hσ ⊢
  rw [weightWith_five h S _ _ _ (hmono (by simp [s]) (by simp [s]) hab)
    (hmono (by simp [s]) (by simp [s]) hbc) (hmono (by simp [s]) (by simp [s]) hcd)
    (hmono (by simp [s]) (by simp [s]) hde), hσ, p₀, p₁, p₂, p₃, p₄, q₀, q₁, q₂, q₃, q₄,
    ← pentValue_map h S _ Q (T.le_palette ω) j₀ j₁ j₂ j₃ j₄,
    ← pentWeight_eq h S _ (Q.map (T.le_palette ω)) j₀ j₁ j₂ j₃ j₄ rfl, ← pentWeightWith_std]
  congr 1
  · funext i
    fin_cases i <;> rfl

end Twist.Pattern.TetTwist

end DouglasReutter.Locality
