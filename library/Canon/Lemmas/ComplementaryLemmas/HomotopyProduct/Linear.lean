import Canon.Lemmas.ComplementaryLemmas.HomotopyProduct.Straighten

/-!
# The product of homotopy classes is bilinear

Let `M` be a module over the ring space `A` of an `E∞`-ring.  The product of a sphere of `A` and a
sphere of `M` (`ComplementaryLemmas.IsHomotopyProduct`) gives a product `π_{n+1} A × π_0 M → π_{n+1} M` of
homotopy classes (`classProduct`, `isHomotopyProduct_iff_classProduct`).  It is additive in each
factor (`classProduct_mul_left`, `classProduct_mul_right`), linear over the points of `A`
(`ComplementaryLemmas.IsHomotopyProduct.smul_left`) and balanced (`classProduct_smul_right`).
-/

open scoped Topology unitInterval Topology.Homotopy TensorProduct
open DeltaGeneratedQuillen GenLoop ContinuousMap

noncomputable section

namespace ComplementaryLemmas.HomotopyProduct

universe u

section Spheres

variable {Y : Type u} [TopologicalSpace Y] {y : Y} {n : ℕ}

/-- A point of the cube lies on the boundary if its last two coordinates do. -/
theorem mem_boundary_right {v : Fin (n + 1 + 2) → I}
    (h : (fun i => v (i.natAdd (n + 1))) ∈ Cube.boundary (Fin 2)) :
    v ∈ Cube.boundary (Fin (n + 3)) :=
  let ⟨i, hi⟩ := h
  ⟨i.natAdd (n + 1), hi⟩

/-- A point of the cube lies on the boundary if its first coordinates do. -/
theorem mem_boundary_left {v : Fin (n + 1 + 2) → I}
    (h : (fun i => v (i.castAdd 2)) ∈ Cube.boundary (Fin (n + 1))) :
    v ∈ Cube.boundary (Fin (n + 3)) :=
  let ⟨i, hi⟩ := h
  ⟨i.castAdd 2, hi⟩

/-- A sphere is a family of squares. -/
theorem isSquareFamily_sphere (δ : Ω^ (Fin (n + 3)) Y y) : IsSquareFamily (n := n) y δ.1 :=
  ⟨fun v h => δ.2 v (mem_boundary_right h), fun v w h h' _ =>
    (δ.2 v (mem_boundary_left h)).trans (δ.2 w (mem_boundary_left h')).symm⟩

/-- Homotopic spheres are homotopic through families of squares. -/
theorem homotopicWith_of_homotopic {δ δ' : Ω^ (Fin (n + 3)) Y y} (h : Homotopic δ δ') :
    HomotopicWith δ.1 δ'.1 (IsSquareFamily (n := n) y) :=
  let ⟨K⟩ := h
  ⟨⟨K.toHomotopy, fun τ => isSquareFamily_sphere
    ⟨⟨fun v => K (τ, v), by fun_prop⟩, fun v hv => (K.eq_fst τ hv).trans (δ.2 v hv)⟩⟩⟩

end Spheres

variable {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P} {M : A.RingSpaceHomotopyModule}
  {n : ℕ} {α α' : Ω^ (Fin (n + 1)) A.carrier A.zero}
  {γ γ' : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2)}
  {δ δ' : Ω^ (Fin (n + 3)) (M.seq.space 2) (M.seq.base 2)}

/-- A sphere that is homotopic to a product is a product. -/
theorem _root_.ComplementaryLemmas.IsHomotopyProduct.congr (h : IsHomotopyProduct M α γ δ)
    (h' : Homotopic δ δ') :
    IsHomotopyProduct M α γ δ' :=
  HomotopicWith.trans h (homotopicWith_of_homotopic h')

/-- The product depends only on the homotopy class of the second factor. -/
theorem _root_.ComplementaryLemmas.IsHomotopyProduct.congr_right (h : IsHomotopyProduct M α γ δ)
    (h' : Homotopic γ' γ) :
    IsHomotopyProduct M α γ' δ := by
  obtain ⟨K⟩ := h'
  refine HomotopicWith.trans ⟨⟨⟨⟨fun r => M.act 2 (α fun i => r.2 (i.castAdd 2),
    K (r.1, fun i => r.2 (i.natAdd (n + 1)))), by fun_prop⟩, fun v => ?_, fun v => ?_⟩,
    fun τ => ⟨fun v hv => ?_, fun v w hv hw hvw => ?_⟩⟩⟩ h
  · exact congrArg (fun x => M.act 2 (α fun i => v (i.castAdd 2), x)) (K.apply_zero _)
  · exact congrArg (fun x => M.act 2 (α fun i => v (i.castAdd 2), x)) (K.apply_one _)
  · exact (congrArg (fun x => M.act 2 (α fun i => v (i.castAdd 2), x))
      ((K.eq_fst τ hv).trans (γ'.2 _ hv))).trans (M.act_base 2 _)
  · exact congrArg (M.act 2) (Prod.ext ((α.2 _ hv).trans (α.2 _ hw).symm)
      (congrArg (fun s => K (τ, s)) (funext hvw)))

section Stretch

variable (i : Fin 2) (c : ℝ) (v : Fin (n + 1 + 2) → I)

/-- Stretching one of the last two coordinates does not change the others. -/
theorem stretchPt_castAdd : (fun k => stretchPt (i.natAdd (n + 1)) c v (Fin.castAdd 2 k)) =
    fun k => v (k.castAdd 2) :=
  funext fun k => Function.update_of_ne (fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega) _ _

/-- Stretching one of the last two coordinates stretches the pair. -/
theorem stretchPt_natAdd : (fun k => stretchPt (i.natAdd (n + 1)) c v (Fin.natAdd (n + 1) k)) =
    stretchPt i c fun k => v (k.natAdd (n + 1)) := by
  funext k
  simp only [stretchPt, Function.update_apply, Fin.natAdd_inj]

end Stretch

/-- The product is additive in the second factor. -/
theorem _root_.ComplementaryLemmas.IsHomotopyProduct.transAt_right (h : IsHomotopyProduct M α γ δ)
    (h' : IsHomotopyProduct M α γ' δ') (i : Fin 2) :
    IsHomotopyProduct M α (transAt i γ γ') (transAt (i.natAdd (n + 1)) δ δ') := by
  obtain ⟨K⟩ := h
  obtain ⟨K'⟩ := h'
  have hl : Continuous fun q : I × (Fin (n + 1 + 2) → I) =>
      K (q.1, stretchPt (i.natAdd (n + 1)) 0 q.2) :=
    K.continuous.comp (continuous_fst.prodMk ((continuous_stretchPt _ 0).comp continuous_snd))
  have hr : Continuous fun q : I × (Fin (n + 1 + 2) → I) =>
      K' (q.1, stretchPt (i.natAdd (n + 1)) 1 q.2) :=
    K'.continuous.comp (continuous_fst.prodMk ((continuous_stretchPt _ 1).comp continuous_snd))
  refine ⟨⟨⟨⟨fun r => if (r.2 (i.natAdd (n + 1)) : ℝ) ≤ 1 / 2 then
    K (r.1, stretchPt (i.natAdd (n + 1)) 0 r.2) else K' (r.1, stretchPt (i.natAdd (n + 1)) 1 r.2),
    hl.if_le hr (by fun_prop) continuous_const fun r hr => ?_⟩, fun v => ?_, fun v => ?_⟩,
    fun τ => ⟨fun v hv => ?_, fun v w hv hw hvw => ?_⟩⟩⟩
  · refine ((K.prop r.1).1 (stretchPt (i.natAdd (n + 1)) 0 r.2) ?_).trans
      ((K'.prop r.1).1 (stretchPt (i.natAdd (n + 1)) 1 r.2) ?_).symm <;> rw [stretchPt_natAdd]
    exacts [⟨i, .inr (by simp [stretchPt, projI, hr])⟩, ⟨i, .inl (by simp [stretchPt, projI, hr])⟩]
  · change ite _ _ _ = M.act 2 (_, transAt i γ γ' _)
    rw [transAt_apply]
    split_ifs
    exacts [(K.apply_zero _).trans (congrArg (M.act 2) (Prod.ext
        (congrArg α (stretchPt_castAdd i 0 v)) (congrArg γ (stretchPt_natAdd i 0 v)))),
      (K'.apply_zero _).trans (congrArg (M.act 2) (Prod.ext
        (congrArg α (stretchPt_castAdd i 1 v)) (congrArg γ' (stretchPt_natAdd i 1 v))))]
  · exact (ite_congr rfl (fun _ => K.apply_one _) fun _ => K'.apply_one _).trans
      (transAt_apply _ _ _ _).symm
  · have hb := stretchPt_mem_boundary (i := i) hv
    change ite _ _ _ = _
    split_ifs with hi
    exacts [(K.prop τ).1 _ ((stretchPt_natAdd i 0 v).symm ▸ hb.1 hi),
      (K'.prop τ).1 _ ((stretchPt_natAdd i 1 v).symm ▸ hb.2 hi)]
  · have he (c : ℝ) := fun k => congrFun ((stretchPt_natAdd i c v).trans
      ((congrArg (stretchPt i c) (funext hvw)).trans (stretchPt_natAdd i c w).symm)) k
    exact ite_congr (congrArg (fun x : I => (x : ℝ) ≤ 1 / 2) (hvw i))
      (fun _ => (K.prop τ).2 _ _ ((stretchPt_castAdd i 0 v).symm ▸ hv)
        ((stretchPt_castAdd i 0 w).symm ▸ hw) (he 0))
      fun _ => (K'.prop τ).2 _ _ ((stretchPt_castAdd i 1 v).symm ▸ hv)
        ((stretchPt_castAdd i 1 w).symm ▸ hw) (he 1)

section Hom

variable (M γ)

/-- The product of the classes of `π_{n+1} A` with the class of `γ`. -/
def productHom (n : ℕ) :
    π_ (n + 1) A.carrier A.zero →* π_ (n + 3) (M.seq.space 2) (M.seq.base 2) :=
  MonoidHom.mk' (fun a => HomotopyGroup.loopsEquiv (n + 2) (HomotopyGroup.loopsEquiv (n + 1)
    (transport (joined_actLoops_zero M γ).somePath (n + 1)
      (piMap (actLoops M γ) rfl (n + 1) a)))) fun a b => by
    have h : piMap (actLoops M γ) rfl (n + 1) (a * b) =
        piMap (actLoops M γ) rfl (n + 1) a * piMap (actLoops M γ) rfl (n + 1) b := by
      refine Quotient.inductionOn₂ a b fun p q => ?_
      have e : loopMap (actLoops M γ) rfl (n + 1) (transAt 0 q p) =
          transAt 0 (loopMap _ rfl (n + 1) q) (loopMap _ rfl (n + 1) p) :=
        GenLoop.ext _ _ fun t => by
          rw [transAt_apply, loopMap_apply, transAt_apply]
          split_ifs <;> rfl
      exact (congrArg _ (HomotopyGroup.mul_spec (i := 0))).trans
        ((congrArg (Quotient.mk _) e).trans (HomotopyGroup.mul_spec (i := 0)).symm)
    rw [h, transport_mul, map_mul, map_mul]

variable {M γ}

/-- A sphere is a product with `γ` exactly if its class is the product with the class of `γ`. -/
theorem isHomotopyProduct_iff :
    IsHomotopyProduct M α γ δ ↔ productHom M γ n (Quotient.mk' α) = Quotient.mk' δ :=
  have h := isHomotopyProduct_transport M α γ (joined_actLoops_zero M γ).somePath
  ⟨fun h' => Quotient.sound (h.homotopic h'), fun h' => h.congr (Quotient.exact h')⟩

variable (M n) in
/-- The product `π_{n+1} A × π_0 M → π_{n+1} M`. -/
def classProduct (a : π_ (n + 1) A.carrier A.zero) (b : π_ 2 (M.seq.space 2) (M.seq.base 2)) :
    π_ (n + 3) (M.seq.space 2) (M.seq.base 2) :=
  productHom M b.out n a

/-- A sphere is a product of two spheres exactly if its class is the product of their classes. -/
theorem isHomotopyProduct_iff_classProduct : IsHomotopyProduct M α γ δ ↔
    classProduct M n (Quotient.mk' α) (Quotient.mk' γ) = Quotient.mk' δ := by
  have h : Homotopic (Quotient.out (Quotient.mk (GenLoop.Homotopic.setoid _ _) γ)) γ :=
    @Quotient.mk_out _ (GenLoop.Homotopic.setoid _ _) γ
  exact ⟨fun h' => isHomotopyProduct_iff.1 (h'.congr_right h),
    fun h' => (isHomotopyProduct_iff.2 h').congr_right h.symm⟩

/-- The product is additive in the first factor. -/
theorem classProduct_mul_left (a a' : π_ (n + 1) A.carrier A.zero)
    (b : π_ 2 (M.seq.space 2) (M.seq.base 2)) :
    classProduct M n (a * a') b = classProduct M n a b * classProduct M n a' b :=
  map_mul _ _ _

/-- The product is additive in the second factor. -/
theorem classProduct_mul_right (a : π_ (n + 1) A.carrier A.zero)
    (b b' : π_ 2 (M.seq.space 2) (M.seq.base 2)) :
    classProduct M n a (b * b') = classProduct M n a b * classProduct M n a b' := by
  refine Quotient.inductionOn a fun α => Quotient.inductionOn₂ b b' fun γ γ' => ?_
  obtain ⟨δ, h⟩ := exists_isHomotopyProduct M α γ
  obtain ⟨δ', h'⟩ := exists_isHomotopyProduct M α γ'
  have e : classProduct M n ⟦α⟧ ⟦γ⟧ = ⟦δ⟧ := isHomotopyProduct_iff_classProduct.1 h
  have e' : classProduct M n ⟦α⟧ ⟦γ'⟧ = ⟦δ'⟧ := isHomotopyProduct_iff_classProduct.1 h'
  refine Eq.trans ?_ (congrArg₂ (fun x y => x * y) e e').symm
  exact (congrArg (classProduct M n _) (HomotopyGroup.mul_spec (i := 0))).trans
    ((isHomotopyProduct_iff_classProduct.1 (h'.transAt_right h 0)).trans
      (HomotopyGroup.mul_spec (N := Fin (n + 3)) (i := Fin.natAdd (n + 1) (0 : Fin 2))).symm)

end Hom

section Scalars

variable (M α γ) in
/-- The map `(t, s) ↦ α(t)·γ(s)`. -/
def sphereMap : C(Fin (n + 1 + 2) → I, M.seq.space 2) :=
  ⟨fun v => M.act 2 (α fun i => v (i.castAdd 2), γ fun i => v (i.natAdd (n + 1))), by fun_prop⟩

/-- The value of the map `(t, s) ↦ α(t)·γ(s)`. -/
theorem sphereMap_append (t : Fin (n + 1) → I) (s : Fin 2 → I) :
    sphereMap M α γ (Fin.append t s) = M.act 2 (α t, γ s) :=
  congrArg (M.act 2) (Prod.ext (congrArg α (funext fun i => Fin.append_left t s i))
    (congrArg γ (funext fun i => Fin.append_right t s i)))

/-- The map `(t, s) ↦ α(t)·γ(s)` is a family of squares. -/
theorem isSquareFamily_sphereMap : IsSquareFamily (M.seq.base 2) (sphereMap M α γ) :=
  ⟨fun _ hv => (congrArg (fun x => M.act 2 (_, x)) (γ.2 _ hv)).trans (M.act_base 2 _),
    fun _ _ hv hw h => congrArg (M.act 2) (Prod.ext ((α.2 _ hv).trans (α.2 _ hw).symm)
      (congrArg γ (funext h)))⟩

variable {a : A.carrier} {c : P.mul.ops 2}

/-- The product is linear in the first factor. -/
theorem _root_.ComplementaryLemmas.IsHomotopyProduct.smul_left (h : IsHomotopyProduct M α γ δ)
    (hα : ∀ t, α' t = A.mulAct.act c ![a, α t]) (hδ : ∀ v, δ' v = M.act 2 (a, δ v)) :
    IsHomotopyProduct M α' γ δ' := by
  obtain ⟨H⟩ := M.act_mul 2 c
  let g : C(M.seq.space 2, M.seq.space 2) := ⟨fun x => M.act 2 (a, x), by fun_prop⟩
  have h₁ : HomotopicWith (sphereMap M α' γ) (g.comp (sphereMap M α γ))
      (IsSquareFamily (M.seq.base 2)) :=
    homotopicWith_of_loopSequence M.seq 2 isSquareFamily_sphereMap
      (isSquareFamily_sphereMap.comp g (M.act_base 2 a))
      ⟨fun p => H (p.1.1, a, α p.2, γ p.1.2), by fun_prop⟩
      (fun t s => (H.apply_zero _).trans
        ((congrArg (fun x => M.act 2 (x, γ s)) (hα t).symm).trans (sphereMap_append t s).symm))
      (fun t s => (H.apply_one _).trans (congrArg g (sphereMap_append t s).symm))
      (fun τ t s hs => congrArg (fun x => H (τ, a, α t, x))
        ((γ.2 s hs).trans (γ.2 0 ⟨0, .inl rfl⟩).symm))
      fun τ s t ht t' ht' => congrArg (fun x => H (τ, a, x, γ s))
        ((α.2 t ht).trans (α.2 t' ht').symm)
  have h₂ := homotopicWith_comp h g (M.act_base 2 a)
  rw [show g.comp δ.1 = δ'.1 from ContinuousMap.ext fun v => (hδ v).symm] at h₂
  exact h₁.trans h₂

/-- The product is balanced: a scalar can be moved from the second factor to the first. -/
theorem _root_.ComplementaryLemmas.IsHomotopyProduct.smul_right (h : IsHomotopyProduct M α γ' δ)
    (hα : ∀ t, α' t = A.mulAct.act c ![a, α t]) (hγ : ∀ s, γ' s = M.act 2 (a, γ s)) :
    IsHomotopyProduct M α' γ δ := by
  obtain ⟨H⟩ := M.act_mul 2 (P.mul.relabel (Equiv.swap 0 1) c)
  refine HomotopicWith.trans (homotopicWith_of_loopSequence M.seq 2 isSquareFamily_sphereMap
    isSquareFamily_sphereMap ⟨fun p => H (p.1.1, α p.2, a, γ p.1.2), by fun_prop⟩
    (fun t s => (H.apply_zero _).trans ?_) (fun t s => (H.apply_one _).trans ?_)
    (fun τ t s hs => congrArg (fun x => H (τ, α t, a, x))
      ((γ.2 s hs).trans (γ.2 0 ⟨0, .inl rfl⟩).symm))
    fun τ s t ht t' ht' => congrArg (fun x => H (τ, x, a, γ s))
      ((α.2 t ht).trans (α.2 t' ht').symm)) h
  · refine (congrArg (fun x => M.act 2 (x, γ s)) ?_).trans (sphereMap_append t s).symm
    refine (A.mulAct.act_relabel _ _ _).trans ((congrArg (A.mulAct.act c) ?_).trans (hα t).symm)
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  · exact (congrArg (fun x => M.act 2 (α t, x)) (hγ s).symm).trans (sphereMap_append t s).symm

/-- The product on classes is balanced. -/
theorem classProduct_smul_right (hα : ∀ t, α' t = A.mulAct.act c ![a, α t])
    (hγ : ∀ s, γ' s = M.act 2 (a, γ s)) : classProduct M n (Quotient.mk' α) (Quotient.mk' γ') =
      classProduct M n (Quotient.mk' α') (Quotient.mk' γ) := by
  obtain ⟨δ, h⟩ := exists_isHomotopyProduct M α γ'
  exact (isHomotopyProduct_iff_classProduct.1 h).trans
    (isHomotopyProduct_iff_classProduct.1 (h.smul_right hα hγ)).symm

end Scalars

end ComplementaryLemmas.HomotopyProduct
