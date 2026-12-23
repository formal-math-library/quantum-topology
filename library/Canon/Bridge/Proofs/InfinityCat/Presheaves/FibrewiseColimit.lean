import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.Fibrewise
import Canon.Bridge.Proofs.InfinityCat.Sifted.LeftBaseChange
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Simplices
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexColimit

/-!
# Colimits over the total space of a left fibration

Let `p : A ⟶ B` be a left fibration and `G` a map on its mapping cylinder whose cylinders on the
fibres are colimit cocones.  Restriction of the cocones under `G` to `A` and to `B` are then
trivial fibrations: over a simplex of `B` the cocones are determined at the end of the last vertex,
the fibre over it is cofinal, and the cone on that fibre is a colimit.  So a cocone on the base is
a colimit exactly when the composite cocone on the total space is one.

See more: Lurie, *Higher topos theory*, Proposition 4.3.3.7 and Lemma 4.3.3.2.

## Main results

* `SSet.mappingCylinder_o.extendsCocones_start`
* `SSet.mappingCylinder_o.exists_cocone_extension`: cylinders into and cocones on the end give
  cocones on the mapping cylinder.
* `SSet.mappingCylinder_o.isColimitCylinder_start_iff_top`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat (fibre fibre_ι_comp range_le_fibre)

universe u

namespace SSet

variable {A B X : SSet.{u}}

variable [Quasicategory X] {p : A ⟶ B}

namespace mappingCylinder_o

variable {d : ℕ} (σ : Δ[d] ⟶ B)

variable (p) in
/-- The mapping cylinder over a simplex of the base. -/
abbrev overSimplexPart : ((Δ[d] : SSet.{u}) ⊗ (mappingCylinder_o p : SSet.{u})).Subcomplex :=
  baseChange.complex ((mappingCylinder_o p).ι ≫ snd _ _) σ

variable (p) in
/-- The mapping cylinder over a simplex of the base, in the mapping cylinder. -/
abbrev toCylinder : (overSimplexPart p σ : SSet.{u}) ⟶ (mappingCylinder_o p : SSet.{u}) :=
  (overSimplexPart p σ).ι ≫ snd _ _

/-- The last vertex of a simplex. -/
abbrev lastVertexPart (d : ℕ) : (Δ[d] : SSet.{u}).Subcomplex :=
  Subcomplex.range (const (stdSimplex.obj₀Equiv.symm (Fin.last d)) : Δ[0] ⟶ Δ[d])

variable (p) in
/-- The part of the mapping cylinder over the last vertex of a simplex. -/
abbrev overLastVertex : (overSimplexPart p σ : SSet.{u}).Subcomplex :=
  (lastVertexPart d).preimage ((overSimplexPart p σ).ι ≫ fst _ _)

/-- The inclusion of the last vertex is right anodyne. -/
theorem rightAnodyne_lastVertexPart : rightAnodyne (lastVertexPart.{u} d).ι := by
  let c : (Δ[0] : SSet.{u}) ⟶ Δ[d] := const (stdSimplex.obj₀Equiv.symm (Fin.last d))
  have e : InfinityCat.orderSimplexMap.{u} (a := 0) (OrderHom.const _ (Fin.last d)) = c :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      stdSimplex.ext _ _ fun i ↦ rfl
  have h := e ▸ InfinityCat.rightAnodyne_lastVertex.{u} d
  have : Mono c := rightAnodyne_le_monomorphisms _ h
  rw [← Subfunctor.toRange_ι c] at h
  exact (rightAnodyne.cancel_left_of_respectsIso _ _).1 h

/-- A simplex at the last vertex is constant there. -/
theorem eq_const_of_mem_lastVertexPart {m : SimplexCategoryᵒᵖ} {x : (Δ[d] : SSet.{u}).obj m}
    (h : x ∈ (lastVertexPart d).obj m) :
    x = (const (stdSimplex.obj₀Equiv.symm (Fin.last d)) : (Δ[d] : SSet.{u}) ⟶ Δ[d]).app m x := by
  obtain ⟨y, rfl⟩ := h
  rfl

variable (p) in
/-- The mapping cylinder over a simplex moved up to its end. -/
noncomputable def pushOver :
    (overSimplexPart p σ : SSet.{u}) ⊗ Δ[1] ⟶ (overSimplexPart p σ : SSet.{u}) :=
  Subcomplex.lift (lift (fst _ _ ≫ (overSimplexPart p σ).ι ≫ fst _ _)
    (toCylinder p σ ▷ Δ[1] ≫ push p)) (by
    rintro m - ⟨z, rfl⟩
    exact z.1.2)

theorem pushOver_ι : pushOver p σ ≫ (overSimplexPart p σ).ι =
    lift (fst _ _ ≫ (overSimplexPart p σ).ι ≫ fst _ _) (toCylinder p σ ▷ Δ[1] ≫ push p) :=
  Subcomplex.lift_ι _ _

theorem ι₀_pushOver : ι₀ ≫ pushOver p σ = 𝟙 _ := by
  rw [← cancel_mono (overSimplexPart p σ).ι, Category.assoc, pushOver_ι, Category.id_comp,
    CartesianMonoidalCategory.comp_lift, ι₀_fst_assoc, ι₀_comp_assoc, ι₀_push, Category.comp_id]
  ext : 1 <;> simp

/-- Over a simplex cocones extend from the end. -/
theorem extendsCocones_top (G : (mappingCylinder_o p : SSet.{u}) ⟶ X) :
    ExtendsCocones ((Subcomplex.range (top p)).preimage (toCylinder p σ))
      (toCylinder p σ ≫ G) := by
  intro W W' a k k₀ k₁
  refine exists_coconeExtension_of_deformation (pushOver p σ) _ W' (ι₀_pushOver σ) ?_ _ a k k₀ k₁
  rintro m ⟨x, e⟩ hz
  refine unionProd_le_preimage_push p m (?_ : (x.1.2, e) ∈ _)
  rcases hz with ⟨-, he⟩ | ⟨hx, -⟩
  exacts [Or.inl ⟨trivial, he⟩, Or.inr ⟨hx, trivial⟩]

/-- Over a simplex cocones extend from the end of the last vertex. -/
theorem extendsCocones_topLastVertex (G : (mappingCylinder_o p : SSet.{u}) ⟶ X) :
    ExtendsCocones ((Subcomplex.range (top p)).preimage (toCylinder p σ) ⊓ overLastVertex p σ)
      (toCylinder p σ ≫ G) := by
  let Tp := (Subcomplex.range (top p)).preimage (toCylinder p σ)
  refine fun {W} ↦ ExtendsCocones.trans inf_le_left ?_ (extendsCocones_top σ G)
  let i : (Δ[d] : SSet.{u}) ⟶ (Tp : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.lift (lift (𝟙 _) (σ ≫ top p)) (by
        rintro m - ⟨x, rfl⟩
        rfl)) (by
      rintro m - ⟨x, rfl⟩
      exact ⟨σ.app m x, rfl⟩)
  have : Mono i := by
    have : ∀ m, Mono (i.app m) := fun m ↦ (mono_iff_injective _).2 fun x y e ↦
      congrArg (fun z ↦ z.1.1.1) e
    exact NatTrans.mono_of_mono_app _
  refine fun {W} ↦ ExtendsCocones.of_mono_cover (i := i) (fun {m} x ↦ Or.inr ⟨x.1.1.1, ?_⟩) ?_
  · obtain ⟨b, hb⟩ := x.2
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    show (top p).app m (σ.app m x.1.1.1) = x.1.1.2
    rw [show σ.app m x.1.1.1 = b from x.1.2.trans
      (congrArg (fun z : (mappingCylinder_o p : SSet.{u}).obj m ↦ z.1.2) hb).symm]
    exact hb
  · have hA : ((Tp ⊓ overLastVertex p σ).preimage Tp.ι).preimage i = lastVertexPart d := by
      ext m x
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(i.app m x).2, h⟩⟩
    rw [hA]
    exact fun {W} W' a k k₀ k₁ ↦
      coneFamily.exists_coconeExtension _ rightAnodyne_lastVertexPart W' _ a k k₀ k₁

variable (p) in
/-- The image of the last vertex of a simplex. -/
abbrev lastImage : B _⦋0⦌ := σ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last d))

/-- The fibre over the image of the last vertex lies over it. -/
theorem app_fibre {m : SimplexCategoryᵒᵖ} (l : (fibre p (lastImage σ) : SSet.{u}).obj m) :
    p.app m l.1 = (const (lastImage σ) : (fibre p (lastImage σ) : SSet.{u}) ⟶ B).app m l :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp p (lastImage σ)) m) l

variable (p) in
/-- The cone on the fibre over the last vertex, in the mapping cylinder over the simplex. -/
noncomputable def coneIncl :
    cone (fibre p (lastImage σ) : SSet.{u}) ⟶ (overSimplexPart p σ : SSet.{u}) :=
  Subcomplex.lift (lift (const (stdSimplex.obj₀Equiv.symm (Fin.last d)))
    (Subcomplex.lift (lift (cone.map (fibre p (lastImage σ)).ι) (const (lastImage σ))) (by
      rintro m - ⟨x, rfl⟩ h
      exact app_fibre σ (x.below h)))) (by
    rintro m - ⟨x, rfl⟩
    exact NatTrans.naturality_apply σ _ _)

instance : Mono (coneIncl p σ) := by
  have : ∀ m, Mono ((coneIncl p σ).app m) := fun m ↦ (mono_iff_injective _).2 fun _ _ e ↦
    cone.map_injective (fun _ _ ↦ Subtype.ext) (congrArg (fun z ↦ z.1.2.1.1) e)
  exact NatTrans.mono_of_mono_app _

theorem coneIncl_mem {m : SimplexCategoryᵒᵖ}
    (x : (cone (fibre p (lastImage σ) : SSet.{u})).obj m) :
    (coneIncl p σ).app m x ∈ (overLastVertex p σ).obj m :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0), rfl⟩

/-- The part over the last vertex is the cone on the fibre. -/
theorem exists_coneIncl_eq {m : SimplexCategoryᵒᵖ} (x : (overSimplexPart p σ : SSet.{u}).obj m)
    (hx : x ∈ (overLastVertex p σ).obj m) : ∃ y, (coneIncl p σ).app m y = x := by
  have hc : σ.app m x.1.1 = (const (lastImage σ) : (Δ[d] : SSet.{u}) ⟶ B).app m x.1.1 :=
    (congrArg (σ.app m) (eq_const_of_mem_lastVertexPart hx)).trans
      (NatTrans.naturality_apply σ _ _)
  have hb : x.1.2.1.2 = (const (lastImage σ) : (Δ[d] : SSet.{u}) ⟶ B).app m x.1.1 :=
    x.2.symm.trans hc
  refine ⟨⟨x.1.2.1.1.height, fun h ↦ ⟨x.1.2.1.1.below h, range_le_fibre p (lastImage σ)
    (yonedaEquiv.symm (x.1.2.1.1.below h) : Δ[m.unop.len] ⟶ A) ?_ m
    ⟨stdSimplex.objEquiv.symm (𝟙 m.unop), yonedaEquiv.apply_symm_apply _⟩⟩⟩, ?_⟩
  · refine SSet.yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (x.1.2.2 h).trans hb
  · exact Subtype.ext (Prod.ext (eq_const_of_mem_lastVertexPart hx).symm (Subtype.ext (Prod.ext
      (ConeSimplex.eq_of rfl fun _ _ ↦ rfl) hb.symm)))

/-- Over a simplex cocones extend from the part over the last vertex. -/
theorem extendsCocones_overLastVertex (G : (mappingCylinder_o p : SSet.{u}) ⟶ X) :
    ExtendsCocones (overLastVertex p σ) (toCylinder p σ ≫ G) := by
  let Nd := overLastVertex p σ
  let T₀ := (Subcomplex.range (top p)).preimage (toCylinder p σ) ⊓ Nd
  refine fun {W} ↦ ExtendsCocones.of_le (A := T₀) inf_le_right (extendsCocones_topLastVertex σ G) ?_
  let i : cone (fibre p (lastImage σ) : SSet.{u}) ⟶ (Nd : SSet.{u}) :=
    Subcomplex.lift (coneIncl p σ) (by
      rintro m - ⟨x, rfl⟩
      exact coneIncl_mem σ x)
  have : Mono i := mono_of_mono_fac (Subcomplex.lift_ι (coneIncl p σ) _)
  refine fun {W} ↦ ExtendsCocones.of_mono_cover (i := i) (fun {m} x ↦ Or.inr ?_) ?_
  · obtain ⟨y, hy⟩ := exists_coneIncl_eq σ x.1 x.2
    exact ⟨y, Subtype.ext hy⟩
  · have hA : (T₀.preimage Nd.ι).preimage i = cone.tipPart _ := by
      ext m x
      exact ⟨fun h ↦ (mem_range_top p).1 h.1,
        fun h ↦ ⟨(mem_range_top p).2 h, coneIncl_mem σ x⟩⟩
    rw [hA]
    exact fun {W} W' a k k₀ k₁ ↦ exists_coconeExtension_of_deformation (cone.push _) _ W'
      (cone.ι₀_push _) (cone.tipPart_unionProd_le _) _ a k k₀ k₁

/-- Over a simplex cocones extend from the start together with the part over the last vertex: the
fibre over the last vertex is cofinal in the total space over the simplex. -/
theorem extendsCocones_start_sup (hp : leftFibrations p)
    (G : (mappingCylinder_o p : SSet.{u}) ⟶ X) :
    ExtendsCocones ((Subcomplex.range (start p)).preimage (toCylinder p σ) ⊔ overLastVertex p σ)
      (toCylinder p σ ≫ G) := by
  let Nd := overLastVertex p σ
  let U := (Subcomplex.range (start p)).preimage (toCylinder p σ) ⊔ Nd
  refine fun {W} ↦
    ExtendsCocones.of_le (A := Nd) le_sup_right (extendsCocones_overLastVertex σ G) ?_
  let i : (baseChange.complex p σ : SSet.{u}) ⟶ (U : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.lift
      ((baseChange.complex p σ).ι ≫ (Δ[d] : SSet.{u}) ◁ start p) (by
      rintro m - ⟨x, rfl⟩
      exact x.2)) (by
      rintro m - ⟨x, rfl⟩
      exact Or.inl ⟨x.1.2, rfl⟩)
  have : Mono i := by
    have : ∀ m, Mono (i.app m) := fun m ↦ (mono_iff_injective _).2 fun x y e ↦
      Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1.1) e)
        ((mono_iff_injective ((start p).app m)).1 inferInstance (congrArg (fun z ↦ z.1.1.2) e :)))
    exact NatTrans.mono_of_mono_app _
  refine fun {W} ↦ ExtendsCocones.of_mono_cover (i := i) (fun {m} x ↦ ?_) ?_
  · rcases x.2 with ⟨a, ha⟩ | hx
    · refine Or.inr ⟨⟨(x.1.1.1, a), x.1.2.trans ?_⟩, Subtype.ext (Subtype.ext (Prod.ext rfl ha))⟩
      exact (congrArg (fun z : (mappingCylinder_o p : SSet.{u}).obj m ↦ z.1.2) ha).symm
    · exact Or.inl hx
  · let f := baseChange.map p (π := (lastVertexPart d).ι ≫ σ) (π' := σ) (lastVertexPart d).ι rfl
    have hf : rightAnodyne f :=
      leftFibrations.preservesRightAnodyne hp _ _ σ rfl rightAnodyne_lastVertexPart
    have : Mono f := rightAnodyne_le_monomorphisms _ hf
    rw [← Subfunctor.toRange_ι f] at hf
    have hr := (rightAnodyne.cancel_left_of_respectsIso _ _).1 hf
    have hA : (Nd.preimage U.ι).preimage i = Subcomplex.range f := by
      ext m x
      refine ⟨fun h ↦ ⟨⟨(⟨x.1.1, h⟩, x.1.2), x.2⟩, rfl⟩, ?_⟩
      rintro ⟨y, rfl⟩
      exact y.1.1.2
    rw [hA]
    exact fun {W} W' a k k₀ k₁ ↦ coneFamily.exists_coconeExtension _ hr W' _ a k k₀ k₁

/-- Cocones on a map on the mapping cylinder of a left fibration that gives colimit cocones on
the fibres extend from the start. -/
theorem extendsCocones_start (hp : leftFibrations p) (G : (mappingCylinder_o p : SSet.{u}) ⟶ X)
    (hG : ∀ b : B _⦋0⦌, IsColimitCylinder ((fibre p b).ι ▷ Δ[1] ≫ body p ≫ G)
      ((top p ≫ G).app _ b)) :
    ExtendsCocones (Subcomplex.range (start p)) G := by
  refine fun {W} ↦ ExtendsCocones.of_fibrewise ((mappingCylinder_o p).ι ≫ snd _ _) _ G fun d σ ↦ ?_
  let S := (Subcomplex.range (start p)).preimage (toCylinder p σ)
  let U := S ⊔ overLastVertex p σ
  show ExtendsCocones S (toCylinder p σ ≫ G)
  refine fun {W} ↦ ExtendsCocones.trans le_sup_left ?_ (extendsCocones_start_sup σ hp G)
  let i : cone (fibre p (lastImage σ) : SSet.{u}) ⟶ (U : SSet.{u}) :=
    Subcomplex.lift (coneIncl p σ) (by
      rintro m - ⟨x, rfl⟩
      exact Or.inr (coneIncl_mem σ x))
  have : Mono i := mono_of_mono_fac (Subcomplex.lift_ι (coneIncl p σ) _)
  refine fun {W} ↦ ExtendsCocones.of_mono_cover (i := i) (fun {m} x ↦ ?_) ?_
  · rcases x.2 with hx | hx
    · exact Or.inl hx
    · obtain ⟨y, hy⟩ := exists_coneIncl_eq σ x.1 hx
      exact Or.inr ⟨y, Subtype.ext hy⟩
  · have hA : (S.preimage U.ι).preimage i = Subcomplex.range (cone.base _) := by
      ext m x
      exact (mem_range_start p).trans (cone.mem_range_base (x := x)).symm
    rw [hA]
    intro W W' a k k₀ k₁
    let g := i ≫ U.ι ≫ toCylinder p σ ≫ G
    have e₁ : cone.body _ ≫ g = (fibre p (lastImage σ)).ι ▷ Δ[1] ≫ body p ≫ G :=
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨l, e⟩ ↦
        congrArg (G.app m) (Subtype.ext (Prod.ext rfl (app_fibre σ l).symm))
    have e₂ : g.app _ (cone.tip _) = (top p ≫ G).app _ (lastImage σ) := by
      refine congrArg (G.app _) (Subtype.ext (Prod.ext ?_ ?_))
      · exact ConeSimplex.eq_of rfl fun h _ ↦ absurd (show (1 : Fin 2) = 0 from h) (by decide)
      · exact (congrArg (fun g ↦ B.map g (lastImage σ)) (Quiver.Hom.unop_inj
          (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans (B.map_id_apply _ _)
    have hg : IsColimitCylinder (cone.body _ ≫ g) (g.app _ (cone.tip _)) := by
      rw [e₁, e₂]
      exact hG _
    have := cone.rlp_reindex_base _ hg W'.ι (inferInstanceAs (Mono _))
    exact coconeSpace_o.exists_coconeExtension_of_hasLiftingProperty (cone.base _) _ W' a k k₀ k₁

/-- A cocone on the mapping cylinder of a left fibration that gives colimit cocones on the fibres
is a colimit on the start exactly when it is one on the end. -/
theorem isColimitCylinder_start_iff_top (hp : leftFibrations p)
    {ξ : (mappingCylinder_o p : SSet.{u}) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hξ : ι₁ ≫ ξ = const z)
    (hfib : ∀ b : B _⦋0⦌, IsColimitCylinder ((fibre p b).ι ▷ Δ[1] ≫ body p ≫ ι₀ ≫ ξ)
      ((top p ≫ ι₀ ≫ ξ).app _ b)) :
    IsColimitCylinder (start p ▷ Δ[1] ≫ ξ) z ↔ IsColimitCylinder (top p ▷ Δ[1] ≫ ξ) z := by
  have hs : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (coconeSpace_o.reindex (start p) (ι₀ ≫ ξ)) :=
    coconeSpace_o.rlp_reindex_of_extension _ _ fun n a ↦
      extendsCocones_start hp _ hfib ∂Δ[n] a
  rw [IsColimitCylinder.precomp_iff_of_rlp hξ _ hs,
    IsColimitCylinder.precomp_iff_of_rlp hξ _ (rlp_reindex_top p (ι₀ ≫ ξ))]

omit [Quasicategory X] in
/-- The cylinder on the source ends in the end. -/
theorem ι₁_body : ι₁ ≫ body p = p ≫ top p :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦
    Subtype.ext (a1 := (ι₁ ≫ body p).app m a) (a2 := (p ≫ top p).app m a)
      (Prod.ext ((cone.eq_tip_of_mem (fun _ ↦ rfl)).trans rfl) rfl)

variable (p) in
/-- A cylinder into the base diagram and a cocone on that diagram give a cocone on a map on the
mapping cylinder. -/
theorem exists_cocone_extension (a : A ⊗ Δ[1] ⟶ X) {c : B ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (ha : ι₁ ≫ a = p ≫ ι₀ ≫ c) (hc : ι₁ ≫ c = const z) :
    ∃ ξ : (mappingCylinder_o p : SSet.{u}) ⊗ Δ[1] ⟶ X, body p ≫ ι₀ ≫ ξ = a ∧
      top p ▷ Δ[1] ≫ ξ = c ∧ ι₁ ≫ ξ = const z := by
  let sec : ∀ Z : SSet.{u}, Z ⟶ Z ⊗ Δ[0] := fun Z ↦
    lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z)
  have hsec : ∀ {Z Z' : SSet.{u}} (f : Z ⟶ Z'), sec Z ≫ f ▷ Δ[0] = f ≫ sec Z' := fun f ↦
    CartesianMonoidalCategory.hom_ext _ _ (by simp [sec])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let G₀ := desc (φ := p) (fst _ Δ[0] ≫ a) (fst _ Δ[0] ≫ ι₀ ≫ c) (by
    simp only [CartesianMonoidalCategory.whiskerRight_fst_assoc, ha])
  let G := sec _ ≫ G₀
  have hGb : body p ≫ G = a := by
    rw [← reassoc_of% hsec (body p), body_desc, CartesianMonoidalCategory.lift_fst_assoc,
      Category.id_comp]
  have hGt : top p ≫ G = ι₀ ≫ c := by
    rw [← reassoc_of% hsec (top p), top_desc, CartesianMonoidalCategory.lift_fst_assoc,
      Category.id_comp]
  let M : SSet.{u} := mappingCylinder_o p
  let T : M.Subcomplex := Subcomplex.range (top p)
  let r : (T.unionProd (⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ B :=
    (T.unionProd ⊥).ι ≫ fst _ _ ≫ (mappingCylinder_o p).ι ≫ snd _ _
  have hr : r ≫ top p = (T.unionProd ⊥).ι ≫ fst _ _ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, w⟩, hx⟩ ↦ ?_
    rcases hx with ⟨-, hw⟩ | ⟨⟨b, hb⟩, -⟩
    · exact hw.elim
    · show (top p).app m x.1.2 = x
      obtain rfl : b = x.1.2 :=
        congrArg (fun q : (mappingCylinder_o p : SSet.{u}).obj m ↦ q.1.2) hb
      exact hb
  obtain ⟨L, L₀, L₁, hL⟩ := exists_coconeExtension_of_deformation (push p) T
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex) (ι₀_push p) (unionProd_le_preimage_push p) G (const z)
    (r ▷ Δ[1] ≫ c) (by rw [ι₀_comp_assoc, ← hGt, reassoc_of% hr])
    (by rw [ι₁_comp_assoc, hc, comp_const, comp_const, comp_const])
  refine ⟨sec M ▷ Δ[1] ≫ L, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, L₀, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, hGb]
  · let e : B ⟶ (T.unionProd (⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
      Subcomplex.lift (top p ≫ sec M) (by
        rintro m - ⟨b, rfl⟩
        exact Or.inr ⟨⟨b, rfl⟩, trivial⟩)
    have he : e ≫ r = 𝟙 B := by
      have : e ≫ (T.unionProd ⊥).ι = top p ≫ sec M := Subcomplex.lift_ι _ _
      rw [reassoc_of% this, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
      exact top_snd p
    have : e ≫ (T.unionProd ⊥).ι = top p ≫ sec M := Subcomplex.lift_ι _ _
    rw [← comp_whiskerRight_assoc, ← this, comp_whiskerRight_assoc, hL, ← comp_whiskerRight_assoc,
      he, id_whiskerRight, Category.id_comp]
  · rw [ι₁_comp_assoc, L₁, comp_const, comp_const]

end mappingCylinder_o

end SSet
